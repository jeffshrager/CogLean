all: guide.pdf

LEAN = $(wildcard ../Cockpit/*.lean) ../../CogLib/CogLib/Memory/Activation.lean \
       ../../CogLib/CogLib/Rep/Distribution.lean ../../CogLib/CogLib/Process/Practice.lean \
       $(wildcard ../real/cockpit_real/*.lean)

guide.pdf: guide.tex gen_snips.py $(LEAN)
	python3 gen_snips.py
	pdflatex -interaction=nonstopmode guide.tex > /dev/null
	pdflatex -interaction=nonstopmode guide.tex > /dev/null
	pdflatex -interaction=nonstopmode guide.tex > /dev/null

clean:
	rm -rf *.aux *.log *.out *.toc snips

.PHONY: all clean
