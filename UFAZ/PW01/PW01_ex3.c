
#include <stdio.h>
#include <string.h> /* for strlen */

int read_line (char line [], int size)
{
  int n, r ;
  char *p ;
  
  p = fgets (line, size, stdin) ;
  if (p == NULL) {
    r = EOF ;
  } else {
    n = strlen (line) ;
    if (n > 0 && line [n - 1] == '\n')
      line [n - 1] = '\0' ;
    r = ! EOF ;         /* anything different from EOF fits */
  }
  return r ;
}

int main (void)
{
  char line1 [100], line2 [100] ;
  unsigned char c ;
  int i, j ;

  (void) read_line (line1, sizeof line1) ;
  
  i = 0 ;
  j = 0 ;
  while ((c = line1 [i]) != '\0')
    {
      if (c < 32 || c > 126 || c == '\'' || c == '\"' || c == '\\')
	{
	  line2 [j++] = '\\' ;
	  switch (c)
	    {
	    case '\n' : line2 [j++] = 'n' ; break ;
	    case '\r' : line2 [j++] = 'r' ; break ;
	    case '\t' : line2 [j++] = 't' ; break ;
	    case '\b' : line2 [j++] = 'b' ; break ;
	    case '\'' : line2 [j++] = '\'' ; break ;
	    case '\"' : line2 [j++] = '\"' ; break ;
	    case '\\' : line2 [j++] = '\\' ; break ;
	    default :
	      /* basic conversion to octal mode */
	      if (c & 0700)
		line2 [j++] = ((c & 0700) >> (2*3)) + '0' ;
	      if (c & 0070)
		line2 [j++] = ((c & 0070) >> (1*3)) + '0' ;
	      line2 [j++] = (c & 0007) + '0' ;
	      break ;
	    }
	}
      else line2 [j++] = c ;
      i++ ;
    }
  line2 [j] = '\0' ;
  puts (line2) ;
}
