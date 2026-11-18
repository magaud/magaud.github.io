#include <stdio.h>

struct foo
{
  char c ;
  char *pc ;
  int i ;
} ;

#define ADRESSE_RELATIVE_DE(s,c) ((size_t) (&((struct s *)0)->c))

main ()
{
  printf ("c  : %ld\n", ADRESSE_RELATIVE_DE (foo, c)) ;
  printf ("pc : %ld\n", ADRESSE_RELATIVE_DE (foo, pc)) ;
  printf ("i  : %ld\n", ADRESSE_RELATIVE_DE (foo, i)) ;
}


