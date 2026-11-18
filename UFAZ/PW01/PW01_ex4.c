#include <stdio.h>
#include <string.h>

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
  int state ;                      /* state of the automata */
  int val ;
  
  (void) read_line (line1, sizeof line1) ;
  
  i = 0 ;
  j = 0 ;
  state = 1 ;
  while (state != -1 && (c = line1 [i]) != '\0')
    {
      switch (state)
	{
	case 1 :                /* normal mode */
	  if (c == '\\')
	    state = 2 ;
	  else
	    line2 [j++] = c ;
	  break ;
	case 2 :                /* "backslash mode" */
	  switch (c)
	    {
	    case '0' : case '1' : case '2' : case '3' : case '4' :
	    case '5' : case '6' : case '7' :
	      val = c - '0' ;
                            state = 3 ;
                            break ;
                       
                        case '\\' : line2 [j++] = '\\' ; state = 1 ; break ;
                        case '\'' : line2 [j++] = '\'' ; state = 1 ; break ;
                        case '\"' : line2 [j++] = '\"' ; state = 1 ; break ;
                        case 'n' : line2 [j++] = '\n' ; state = 1 ; break ;
                        case 'r' : line2 [j++] = '\r' ; state = 1 ; break ;
                        case 't' : line2 [j++] = '\t' ; state = 1 ; break ;
                        case 'b' : line2 [j++] = '\b' ; state = 1 ; break ;
                        default :
                            state = -1 ;
                            break ;
                    }
                    break ;
                case 3 :                /* reads backslash and one digit */
                    if (c >= '0' && c <= '7')
                    {
                        val = (val * 8) + c - '0' ;
                        state = 4 ;
                    }
                    else
                    {
                        line2 [j++] = val ;
                        i-- ; /* go backward to handle the character */
                        state = 1 ;
                    }
                    break ;
                case 4 :                /* reads backslash + 2 digits */
                    if (c >= '0' && c <= '7')
                        val = (val * 8) + c - '0' ;
                    else
                        i-- ; /* goes backward to handle the character */
                    line2 [j++] = val ;
                    state = 1 ;
                    break ;
            }
            i++ ;
       }
        if (state > 1)
            line2 [j++] = val ;
        line2 [j] = '\0' ;
        puts (line2) ;
    }

