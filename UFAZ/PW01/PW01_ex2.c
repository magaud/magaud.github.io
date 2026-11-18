#include <stdio.h>
#include <stdlib.h> /* for exit */
#include <string.h> /*for strlen */

struct month
{
  char name [9 + 1] ;
  int days ;
} ;

struct month tmonth [] =
  {
    "january",     31,
    "february",    28,
    "march",       31,
    "april",       30,
    "may",         31,
    "june",        30,
    "july",        31,
    "august",       31,
    "september",   30,
    "october",     31,
    "november",    30,
    "december",    31,
  } ;

int read_line (char line [], int size)
{
  int n, r ;
  char *p ;
  
  p = fgets (line, size, stdin) ;
  if (p == NULL) {
    r = EOF ;
  } else
    {
      n = (int) strlen (line) ;
      if (n > 0 && line [n - 1] == '\n')
	line [n - 1] = '\0' ;
      r = ! EOF ;         /* anything different from EOF is ok */
    }
  return r ;
}

int main (void)
{
  char line [100] ;
  int i ;
  
  (void) read_line (line, sizeof line) ;
  for (i = 0 ; i < 12 ; i++)
    {
      if (strcmp (line, tmonth [i].name) == 0)
	{
	  printf ("number = %d\n", i + 1) ;
	  printf ("number of days = %d\n", tmonth [i].days) ;
	  exit(0) ;
	}
    }
  fprintf (stderr, "month '%s' does not exist\n", line) ;
  exit(1) ;
}
