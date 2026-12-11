# Lean image for the lean-* work units: the Docker twin of hpc/container/lean.def, for building on a
# machine with Docker and converting on the cluster without root:
#
#   hpc/build_images.sh docker lean          (or by hand, from the repository root:)
#   git rev-parse HEAD > hpc/container/COMMIT
#   docker build --platform linux/amd64 -f hpc/container/Dockerfile.lean -t gol-lean:4.35.0 .
#   docker save gol-lean:4.35.0 -o gol-lean_4.35.0.tar                     (then copy to the cluster)
#   apptainer build gol-lean_4.35.0.sif docker-archive://gol-lean_4.35.0.tar
#
# The image holds elan, Lean (the version in lean-toolchain) and /opt/gol-lean-deps/.lake/packages
# (Mathlib and its dependencies at the revisions of lake-manifest.json, with the prebuilt oleans from
# the Mathlib cache).  A job binds a checkout of the repository, copies the packages into it and runs
# `lake build <targets>` (hpc/submit.py, hpc/slurm/lean_build.sbatch).
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive PIP_NO_CACHE_DIR=1 PYTHONUNBUFFERED=1
RUN apt-get update && apt-get install -y --no-install-recommends curl git ca-certificates build-essential \
        python3 python3-pip rsync zstd \
    && rm -rf /var/lib/apt/lists/*

# the gol-density package, for `gol-density unit run`
WORKDIR /opt/gol-density
COPY pyproject.toml README.md ./
COPY src ./src
COPY hpc/container/COMMIT ./COMMIT
RUN pip3 install --break-system-packages /opt/gol-density

# elan and the toolchain of lean-toolchain
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
WORKDIR /opt/gol-lean-deps
COPY lean-toolchain lakefile.toml lake-manifest.json ./
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
        | sh -s -- -y --no-modify-path --default-toolchain "$(cat lean-toolchain)"

# Mathlib and its dependencies with the downloaded build cache; a stub library so that lake resolves
# the packages.  The download cache in ~/.cache is dropped: the unpacked oleans are what lake uses
RUN mkdir -p GolDensity && echo "" > GolDensity.lean \
    && lake exe cache get \
    && rm -rf /root/.cache/mathlib \
    && chmod -R a+rX /opt/elan /opt/gol-lean-deps

WORKDIR /
