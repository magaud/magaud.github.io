#include <unistd.h>
#define     EOF     -1

int getchar1 (void)         /* renvoie un "int" et pas un "char" */
{
  unsigned char c ;
  
  return read (0, &c, 1) == 1 ? c : EOF ;
}


