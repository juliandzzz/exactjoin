MODULE_big = pg_exactjoin
OBJS = pg_exactjoin.o

SOLVER_LIB_DIR = $(abspath ../solver/target/release)
SHLIB_LINK = -L$(SOLVER_LIB_DIR) -lexactjoin -Wl,-rpath,$(SOLVER_LIB_DIR)

PG_CONFIG ?= /opt/homebrew/opt/postgresql@17/bin/pg_config
PGXS := $(shell $(PG_CONFIG) --pgxs)
include $(PGXS)
