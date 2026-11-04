# Figures of dangerous_configurations.tex.
# The JSON data (allowed33.json, crystals.json, orbit41.json, halforbit.json, tori.json, junction.json)
# are written by extract_data.py and junction.py, which run from search/ (see their docstrings).
BLENDER ?= /Applications/Blender.app/Contents/MacOS/Blender
STACKS = stack_half.png stack_crystal31.png stack_orbit41.png stack_junction.png

all: tradeoff.pdf windows.pdf $(STACKS)

tradeoff.pdf kappa.pdf tori.pdf: make_charts.py crystals.json tori.json
	python3 make_charts.py

windows.pdf family.pdf crystals.pdf: make_diagrams.py gluelib.py allowed33.json crystals.json
	python3 make_diagrams.py

stack_%.json: make_stacks.py gluelib.py
	python3 make_stacks.py

stack_%.png: stack_%.json glue_stack_blender.py
	$(BLENDER) -b -P glue_stack_blender.py -- $< $@

.PHONY: all
