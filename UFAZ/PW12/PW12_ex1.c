#include <stdio.h>

struct foo
{
  char c ;
  char *pc ;
  int i ;
} ;

int main (int argc, char *argv [])
{
  printf ("void     : %zd\n", sizeof (void)) ;
  printf ("int      : %zd\n", sizeof (int)) ;
  printf ("char     : %zd\n", sizeof (char)) ;
  printf ("char *   : %zd\n", sizeof (char *)) ;
  printf ("struct   : %zd\n", sizeof (struct foo)) ;
  printf ("struct * : %zd\n", sizeof (struct foo *)) ;
}

