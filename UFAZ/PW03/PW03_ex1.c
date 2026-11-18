#include <stdio.h>
#include <unistd.h> // read
#include <fcntl.h> // O_READONLY...
#include <stdlib.h> // exit

#define     MAXBUF  1024
#define     DEFMODE 0666

int copie (int fs, int fd)
{
  char buf [MAXBUF] ;
  int n ;
  
  while ((n = read (fs, buf, MAXBUF)) > 0)
    if (write (fd, buf, n) != n)
      return -1 ;
  return n ;                              /* -1 ou 0 */
}

int copier (char source [], char dest [])
{
  int fs, fd ;
  int n ;
  
  fs = open (source, O_RDONLY) ;
  if (fs == -1)
    return -1 ;
  
  fd = open (dest, O_WRONLY | O_CREAT | O_TRUNC, DEFMODE) ;
  if (fd == -1)
    {
      close (fs) ;
      return -1 ;
    }
  
  n = copie (fs, fd) ;
  
  close (fs) ;
  close (fd) ;
  
  return n ;
}

int main (int argc, char *argv [])
{
  if (copier ("foo", "bar") == -1)
    {
      perror ("") ;
      exit (1) ;
    }
  exit (0) ;
}
