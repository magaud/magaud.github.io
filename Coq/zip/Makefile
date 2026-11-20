COQTOP=/usr/local/coq-7.2
OPTIONS=
COQDEP=coqdep
COQLIBS=""

%.vo : %.v 
	$(COQTOP)/bin/coqc -q $(OPTIONS) $<

include .depend

depend:
	rm -f .depend
	$(COQDEP) -i $(COQLIBS) *.v *.ml *.mli >.depend

clean:	
	rm -f *.vo *~
