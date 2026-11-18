#include <stdio.h>
#include <stdlib.h>
#include <sys/types.h>
#include <sys/stat.h>

#define     MAXBUF  512

void separe (char *chaine, char *tab [])
{
  static char buffer [MAXBUF] ;
  char *p, *q ;
  int ntab ;
  
  ntab = 0 ;
  p = buffer ;
  q = chaine ;
  while (*q != '\0')
    {
      tab [ntab++] = p ;
      while (*q != '\0' && *q != ':')
	*p++ = *q++ ;
      *p++ = '\0' ;
      
      if (*q == ':')
	q++ ;
    }
  tab [ntab] = NULL ;
}

int main (int argc, char *argv [])
{
  int i ;
  char *tab [20] ;
  char *p ;
  struct stat stbuf ;
  char buf [MAXBUF] ;
  
  switch (argc)
    {
    case 1 :
      p = getenv ("HOME") ;
      if (chdir (p) == -1)
	{
	  fprintf (stderr, "cannot chdir to %s\n", p) ;
	  perror ("") ;
	  exit (1) ;
	}
      break ;
    case 2 :
      if (strchr (argv [1], '/') != NULL)
	{
	  tab [0] = "" ;
	  tab [1] = NULL ;
	}
      else separe (getenv ("CDPATH"), tab) ;
      
      i = 0 ;
      while (tab [i] != NULL)
	{
	  snprintf (buf, sizeof buf, "%s/%s", tab [i], argv [1]) ;
	  if (stat (buf, &stbuf) != -1 &&
	      (stbuf.st_mode & S_IFMT) == S_IFDIR)
	    {
	      if (chdir (buf) == -1)
		{
		  fprintf (stderr, "cannot chdir to %s\n", buf) ;
		  perror ("") ;
		  exit (1) ;
		}
	      break ;
	    }
	  i++ ;
	}
      if (tab [i] == NULL)
	{
	  fprintf (stderr, "cannot chdir to %s\n", argv [1]) ;
	  exit (1) ;
	}
      break ;
    default :
      fprintf (stderr, "usage: chdir [dir]\n") ;
      exit (1) ;
    }
  exit (0) ;
}

/*
    Pourquoi cette commande ne peut pas marcher : la notion de
    répertoire courant est une notion strictement locale à un
    processus. La commande est exécutée par un processus séparé
    du shell, elle change donc son répertoire courant, mais pas
    celui du shell.
*/
