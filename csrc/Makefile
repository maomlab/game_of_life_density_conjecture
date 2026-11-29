# C tools of the gol-density project.  `make` builds everything into csrc/bin/.
#   make ARCH=native     tune for the build machine (do not use for binaries shared across a cluster)
#   make test            smoke tests on small parameters (seconds)
CC      ?= cc
ARCH    ?=
CFLAGS  ?= -O3 -Wall -Wno-unused-result $(if $(ARCH),-march=$(ARCH),)
LDLIBS  := -lpthread -lm
BIN     := bin

THREADED := fam_core fam_core_dfs fam_core_sym fam_core_fast fam_tight vper_tight vper_sym vper_shear thin_price hall_fam
PLAIN    := cycles p2dump r22 drup_check hb_vper hb_vper2 hb_strip hb_strip2
TOOLS    := $(THREADED) $(PLAIN)

all: $(addprefix $(BIN)/,$(TOOLS))

$(BIN)/%: %.c deadline.h | $(BIN)
	$(CC) $(CFLAGS) -o $@ $< $(LDLIBS)

$(BIN):
	mkdir -p $(BIN)

test: all
	sh ./smoke_test.sh

clean:
	rm -rf $(BIN)

.PHONY: all test clean
