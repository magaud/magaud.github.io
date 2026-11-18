#include <sys/types.h>
#include <sys/stat.h>

void main (int argc, char *argv [])
{
  struct stat stbuf ;
  char *type ;
  int mask ;
  char prot [9 + 1], *p ;
  
  if (stat (argv [1], &stbuf) != 0)
    {
      perror ("cannot stat") ;
      exit (1) ;
    }
  
  switch (stbuf.st_mode & S_IFMT)
    {
    case S_IFDIR :
      type = "répertoire" ;
      break ;
    case S_IFREG :
      type = "fichier normal" ;
      break ;
    case S_IFBLK :
    case S_IFCHR :
      type = "fichier spécial" ;
      break ;
    default :
      type = "???" ;
      break ;
    }
  
  strcpy (prot, "rwxrwxrwx") ;
  p = prot ;
  mask = 0400 ;
  while (mask != 0)
    {
      if ((stbuf.st_mode & mask) == 0)
	*p = '-' ;
      p++ ;
      mask >>= 1 ;
    }
  
  printf ("%s\ttype : %s\tprotections : %s\n", argv [1], type, prot) ;
}


