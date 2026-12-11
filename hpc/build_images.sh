#!/bin/bash
# Build the container images.  Run from the repository root.
#   hpc/build_images.sh apptainer [compute|lean|all]   on a machine with Apptainer (cluster login node)
#   hpc/build_images.sh docker [compute|lean|all]      on a machine with Docker (no root on the cluster);
#        then copy the .tar files to the cluster and convert there:
#        apptainer build gol-density_0.5.0.sif docker-archive://gol-density_0.5.0.tar
#        apptainer build gol-lean_4.35.0.sif docker-archive://gol-lean_4.35.0.tar
set -euo pipefail
cd "$(dirname "$0")/.."
VERSION=0.5.0
LEAN_VERSION=$(sed -e 's/.*:v//' lean-toolchain)     # 4.35.0
git rev-parse HEAD > hpc/container/COMMIT
mode=${1:-apptainer}; what=${2:-all}
case "$mode" in
  apptainer)
    cmd=$(command -v apptainer || command -v singularity)
    if [ "$what" = compute ] || [ "$what" = all ]; then
      "$cmd" build --fakeroot "gol-density_${VERSION}.sif" hpc/container/gol-density.def
    fi
    if [ "$what" = lean ] || [ "$what" = all ]; then
      "$cmd" build --fakeroot "gol-lean_${LEAN_VERSION}.sif" hpc/container/lean.def
    fi ;;
  docker)
    # (2026-12-11) both images; build here, convert on the cluster (no root needed there)
    if [ "$what" = compute ] || [ "$what" = all ]; then
      docker build --platform linux/amd64 -f hpc/container/Dockerfile -t "gol-density:${VERSION}" .
      docker save "gol-density:${VERSION}" -o "gol-density_${VERSION}.tar"
    fi
    if [ "$what" = lean ] || [ "$what" = all ]; then
      docker build --platform linux/amd64 -f hpc/container/Dockerfile.lean -t "gol-lean:${LEAN_VERSION}" .
      docker save "gol-lean:${LEAN_VERSION}" -o "gol-lean_${LEAN_VERSION}.tar"
    fi
    echo "copy the .tar files to the cluster (\$HOME/containers) and run there:"
    if [ "$what" = compute ] || [ "$what" = all ]; then
      echo "  apptainer build gol-density_${VERSION}.sif docker-archive://gol-density_${VERSION}.tar"
    fi
    if [ "$what" = lean ] || [ "$what" = all ]; then
      echo "  apptainer build gol-lean_${LEAN_VERSION}.sif docker-archive://gol-lean_${LEAN_VERSION}.tar"
    fi ;;
  *) echo "usage: $0 apptainer|docker [compute|lean|all]"; exit 1 ;;
esac
