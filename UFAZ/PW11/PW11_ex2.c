#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <signal.h>
#include <time.h>

/* GCC specific */
#define     UNUSED __attribute__ ((unused))

#define     FICHIER         "toto"

volatile sig_atomic_t recu_sigint, recu_sigterm ;

void raler (char *msg)
{
  perror (msg) ;
  exit (1) ;
}

void traite_sigint (UNUSED int signum)
{
  recu_sigint = 1 ;
}

void traite_sigterm (UNUSED int signum)
{
  recu_sigterm = 1 ;
}

void ecrire_valeur (sig_atomic_t compteur, FILE *fp)
{
  char *date_en_clair ;
  time_t date_en_secondes ;
  
  date_en_secondes = time ((time_t *) 0) ;
  date_en_clair = ctime (&date_en_secondes) ;
  date_en_clair [24] = '\0' ;             /* 26 car., termine par \n\0 */
  
  fprintf (fp, "%s %d\n", date_en_clair, compteur) ;
}

int main (void)
{
  struct sigaction action ;
  sig_atomic_t compteur = 0 ;
  FILE *fp ;
  
  printf ("Je suis le processus %d\n", getpid ()) ;
  
  recu_sigint = recu_sigterm = 0 ;
  
  action.sa_flags = 0 ;
  sigemptyset (&action.sa_mask) ;
  
  action.sa_handler = traite_sigint ;
  if (sigaction (SIGINT, &action, NULL) == -1)
    raler ("sigaction SIGINT") ;
  
  action.sa_handler = traite_sigterm ;
  if (sigaction (SIGTERM, &action, NULL) == -1)
    raler ("sigaction SIGTERM") ;
  
  fp = fopen (FICHIER, "a") ;
  if (fp == NULL)
    raler ("fopen") ;
  
  compteur = 0 ;
  while (recu_sigterm == 0)
    {
      if (recu_sigint)
	{
	  recu_sigint = 0 ;
	  ecrire_valeur (compteur, fp) ;
	}
      compteur++ ;
    }
  
  ecrire_valeur (compteur, fp) ;
  fprintf (fp, "fin\n") ;
  fclose (fp) ;
  
  exit (0) ;
}
