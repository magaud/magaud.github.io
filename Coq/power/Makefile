COQTOP=/home/magaud/adk/coq-8.0pl2/
COQC=$(COQTOP)/bin/coqc 
OPTIONS=-q -dump-glob glob.data

all:	power.vo power2.vo power_iter.vo power_cps.vo

%.vo:	%.v 
	$(COQC) $(OPTIONS) $*

depend:	
	rm Make
	coqdep *.v > Make

clean:	
	rm -f *.vo *~ *.html glob.data

web:	all
	coqdoc -glob-from glob.data *.v

include Make