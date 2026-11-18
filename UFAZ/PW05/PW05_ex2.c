#include <stdio.h>
#include <sys/types.h>
#include <dirent.h>

int main (int argc, char *argv [])
{
  DIR *dp ;
  struct dirent *d ;
  
  if (argc != 2)
    {
      fprintf (stderr, "usage: %s dir\n", argv [0]) ;
      exit (1) ;
    }
  
  dp = opendir (argv [1]) ;
  if (dp == NULL)
    {
      fprintf (stderr, "cannot open %s\n", argv [1]) ;
      exit (1) ;
    }
  
  while ((d = readdir (dp)) != NULL)
    {
      if (d->d_name [0] != '.')
	puts (d->d_name) ;
    }
  
  closedir (dp) ;
  
  exit (0) ;
}


