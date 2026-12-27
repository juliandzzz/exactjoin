#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SupportStateMode {
    HashMap,
    Dense,
}

impl SupportStateMode {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::HashMap => "hashmap",
            Self::Dense => "dense",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TieOrder {
    Fifo,
    Lifo,
    PartitionAscending,
}

impl TieOrder {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Fifo => "fifo",
            Self::Lifo => "lifo",
            Self::PartitionAscending => "partition-ascending",
        }
    }
}
