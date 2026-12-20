use serde::de::{DeserializeSeed, Deserializer, MapAccess, Visitor};
use serde::Deserialize;
use std::borrow::Cow;
use std::collections::HashMap;
use std::convert::Infallible;
use std::hash::Hash;
use std::marker::PhantomData;

#[derive(Clone, Debug, Deserialize)]
#[serde(bound(deserialize = "K: Deserialize<'de> + Eq + Hash"))]
pub struct InputRoot<'a, K = u128> {
    #[serde(borrow)]
    pub cases: Vec<InputCase<'a, K>>,
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(bound(deserialize = "K: Deserialize<'de> + Eq + Hash"))]
pub struct InputCase<'a, K = u128> {
    pub name: String,
    pub n: usize,
    pub m: usize,
    pub edges: Vec<[usize; 2]>,
    #[serde(default, borrow, deserialize_with = "deserialize_cardinalities")]
    pub cards: HashMap<K, Cow<'a, str>>,
    pub base_cards: Option<Vec<String>>,
    pub edge_selectivities: Option<Vec<String>>,
    pub card_floor: Option<String>,
    #[serde(default)]
    pub connected_support_count: Option<usize>,
}

impl<'a> InputCase<'a, u64> {
    pub(crate) fn widen(self) -> InputCase<'a, u128> {
        self.try_map_keys(|key| Ok::<_, Infallible>(u128::from(key)))
            .unwrap_or_else(|never| match never {})
    }
}

impl<'a> InputCase<'a, u128> {
    pub(crate) fn narrow(self) -> Result<InputCase<'a, u64>, String> {
        self.try_map_keys(|key| {
            u64::try_from(key).map_err(|_| format!("support mask {key} exceeds 64 bits"))
        })
    }
}

impl<'a, K> InputCase<'a, K> {
    fn try_map_keys<T, E>(
        self,
        mut convert: impl FnMut(K) -> Result<T, E>,
    ) -> Result<InputCase<'a, T>, E>
    where
        T: Eq + Hash,
    {
        let mut cards = HashMap::with_capacity(self.cards.len());
        for (key, value) in self.cards {
            cards.insert(convert(key)?, value);
        }
        Ok(InputCase {
            name: self.name,
            n: self.n,
            m: self.m,
            edges: self.edges,
            cards,
            base_cards: self.base_cards,
            edge_selectivities: self.edge_selectivities,
            card_floor: self.card_floor,
            connected_support_count: self.connected_support_count,
        })
    }
}

fn deserialize_cardinalities<'de, D, K>(
    deserializer: D,
) -> Result<HashMap<K, Cow<'de, str>>, D::Error>
where
    D: Deserializer<'de>,
    K: Deserialize<'de> + Eq + Hash,
{
    deserializer.deserialize_map(CardinalityMapVisitor(PhantomData))
}

struct CardinalityMapVisitor<K>(PhantomData<K>);

impl<'de, K> Visitor<'de> for CardinalityMapVisitor<K>
where
    K: Deserialize<'de> + Eq + Hash,
{
    type Value = HashMap<K, Cow<'de, str>>;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a support-mask to cardinality map")
    }

    fn visit_map<A>(self, mut access: A) -> Result<Self::Value, A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut cards = HashMap::with_capacity(access.size_hint().unwrap_or(0));
        while let Some(mask) = access.next_key::<K>()? {
            cards.insert(mask, access.next_value_seed(CardinalityTextSeed)?);
        }
        Ok(cards)
    }
}

struct CardinalityTextSeed;

impl<'de> DeserializeSeed<'de> for CardinalityTextSeed {
    type Value = Cow<'de, str>;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_str(CardinalityTextVisitor)
    }
}

struct CardinalityTextVisitor;

impl<'de> Visitor<'de> for CardinalityTextVisitor {
    type Value = Cow<'de, str>;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a cardinality string")
    }

    fn visit_borrowed_str<E>(self, value: &'de str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(Cow::Borrowed(value))
    }

    fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(Cow::Owned(value.to_owned()))
    }

    fn visit_string<E>(self, value: String) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(Cow::Owned(value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn converting_key_width_moves_cardinality_text() {
        let json = br#"{"cases":[{"name":"mixed","n":2,"m":1,"edges":[[0,1]],"cards":{"1":"9","2":"1\u0035","3":"24"},"connected_support_count":3}]}"#;
        let root: InputRoot<'_, u64> = serde_json::from_slice(json).unwrap();
        let case = root.cases.into_iter().next().unwrap();
        let owned_text = case.cards[&2].as_ptr();
        let borrowed_text = case.cards[&1].as_ptr();
        let wide = case.widen();
        assert!(matches!(wide.cards.get(&1), Some(Cow::Borrowed("9"))));
        assert_eq!(wide.cards[&1].as_ptr(), borrowed_text);
        assert_eq!(wide.cards[&2].as_ptr(), owned_text);
        let narrow = wide.narrow().unwrap();
        assert_eq!(narrow.cards[&2].as_ptr(), owned_text);
        assert_eq!(narrow.name, "mixed");
        assert_eq!(narrow.edges, [[0, 1]]);
        assert_eq!(narrow.connected_support_count, Some(3));
    }

    #[test]
    fn narrowing_checks_non_root_keys_without_truncation() {
        let wide = InputCase {
            cards: HashMap::from([(3, Cow::Borrowed("1")), (1u128 << 64, Cow::Borrowed("2"))]),
            n: 2,
            ..InputCase::default()
        };
        assert!(wide.narrow().is_err());
    }
}
