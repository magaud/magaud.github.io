#include <stdio.h>
#include <unistd.h>
#include <signal.h>

/* GCC specific */
#define     UNUSED  __attribute__ ((unused))

volatile sig_atomic_t compteur ;

void handler (UNUSED int signum)
{
  compteur++ ;
  printf ("compteur = %d\n", compteur) ;
}

int main (void)
{
  compteur = 0 ;                  /* inutile, mais plus propre */
  signal (SIGINT, handler) ;
  while (compteur < 5)
    pause () ;
  return 0 ;
}


