//! Budgeted compatible-cut charts for induced tree regions.

use num_bigint::BigUint;

use super::super::cardinality::FactorizedTreeData;
use super::super::model::Mask;
use super::super::strong_bounds::ShapeCharts;

pub(super) type ChartId = u8;
pub(super) const NO_CHART: ChartId = 0;
pub(super) const MIN_REGION: u32 = 12;
pub(super) const WARMUP_PROBES: u64 = 16;
const MAX_CHARTS: usize = 96;
const DEEP_QUOTA: usize = 48;
const MAX_ROW_BYTES: usize = 160 * 1024;

struct Region {
    mask: Mask,
    proper: Box<[BigUint]>,
    // When present: pair row followed by triple row, both of proper.len().
    class_floors: Box<[BigUint]>,
}

pub(super) struct LocalShapes {
    kernel: ShapeCharts,
    regions: Vec<Region>,
    charged_bytes: usize,
    deep_count: usize,
}

impl LocalShapes {
    pub(super) fn new(tree: &FactorizedTreeData) -> Self {
        Self {
            kernel: ShapeCharts::new(tree),
            regions: Vec::new(),
            charged_bytes: 0,
            deep_count: 0,
        }
    }

    pub(super) fn fits_root(size: u32, scale: &BigUint, classed: bool) -> bool {
        row_charge(size, scale, classed) <= MAX_ROW_BYTES
    }

    pub(super) fn row_budget_used(&self) -> usize {
        self.charged_bytes
    }

    pub(super) fn len(&self) -> usize {
        self.regions.len()
    }

    fn region(&self, id: ChartId) -> &Region {
        &self.regions[usize::from(id - 1)]
    }

    // Both charts contain the node, including at a DAG merge. Prefer the
    // smaller region, keeping the previous node lower bound independently.
    pub(super) fn inherited(&self, own: ChartId, incoming: ChartId) -> ChartId {
        let incoming = incoming.max(1); // chart 1 covers the whole input
        if own == NO_CHART || self.region(incoming).proper.len() < self.region(own).proper.len() {
            incoming
        } else {
            own
        }
    }

    pub(super) fn proper(&self, id: ChartId, mask: Mask) -> &BigUint {
        let chart = self.region(id.max(1));
        debug_assert_eq!(mask & !chart.mask, 0);
        &chart.proper[mask.count_ones() as usize]
    }

    pub(super) fn pair(&self, id: ChartId, size: u32) -> Option<&BigUint> {
        self.region(id.max(1)).class_floors.get(size as usize)
    }

    pub(super) fn triple(&self, id: ChartId, size: u32) -> Option<&BigUint> {
        let chart = self.region(id.max(1));
        chart.class_floors.get(chart.proper.len() + size as usize)
    }

    pub(super) fn should_refine(
        &self,
        id: ChartId,
        mask: Mask,
        scale: &BigUint,
        classed: bool,
    ) -> bool {
        let size = mask.count_ones();
        let parent = self.region(id.max(1));
        let peeled = parent.mask.count_ones() - size;
        let shallow = self.regions[0].mask.count_ones() - size <= 5;
        size >= MIN_REGION
            && peeled > 0
            && (shallow || peeled >= 4)
            && self.regions.len() < MAX_CHARTS
            && (shallow || self.deep_count < DEEP_QUOTA)
            && self.charged_bytes + row_charge(size, scale, classed) <= MAX_ROW_BYTES
    }

    pub(super) fn build(
        &mut self,
        mask: Mask,
        parent: ChartId,
        scale: &BigUint,
        classed: bool,
    ) -> ChartId {
        let (mut proper, mut class_floors) = if classed {
            let d = self.kernel.proper_by_class_in(mask, scale);
            let mut floors = d.at_least_two.into_vec();
            floors.extend(d.at_least_three);
            (d.proper, floors.into_boxed_slice())
        } else {
            (self.kernel.proper_scaled_in(mask, scale), Box::default())
        };
        if parent != NO_CHART {
            let inherited = self.region(parent);
            debug_assert_eq!(mask & !inherited.mask, 0);
            strengthen(&mut proper, &inherited.proper);
            if classed {
                let (pair, triple) = class_floors.split_at_mut(proper.len());
                let (parent_pair, parent_triple) =
                    inherited.class_floors.split_at(inherited.proper.len());
                strengthen(pair, parent_pair);
                strengthen(triple, parent_triple);
            }
            if self.regions[0].mask.count_ones() - mask.count_ones() > 5 {
                self.deep_count += 1;
            }
        }
        self.charged_bytes += row_charge(mask.count_ones(), scale, classed);
        self.regions.push(Region {
            mask,
            proper,
            class_floors,
        });
        self.regions.len() as ChartId
    }
}

fn strengthen(target: &mut [BigUint], inherited: &[BigUint]) {
    for (out, previous) in target.iter_mut().zip(inherited) {
        if *out < *previous {
            out.clone_from(previous);
        }
    }
}

// Charge each retained cell for its header plus room for a scaled u128
// product (limb-rounded). The row budget includes the first chart. Compiler
// scratch, transient rows during construction and allocator metadata are separate.
fn row_charge(size: u32, scale: &BigUint, classed: bool) -> usize {
    let limb_bytes = ((scale.bits() as usize + 128).div_ceil(64) + 1) * 8;
    std::mem::size_of::<Region>()
        + (size as usize + 1)
            * (1 + 2 * usize::from(classed))
            * (std::mem::size_of::<BigUint>() + limb_bytes)
}