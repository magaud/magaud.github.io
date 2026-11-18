 
/* size of a pipe */

#include <signal.h>

#define     INCREMENT       1024
long taille ;

void afficher (int signo)
{
  printf ("%d octets\n", taille) ;
  exit (0) ;
}

main ()
{
  char buf [INCREMENT] ;
  int pipefd [2] ;
  
  pipe (pipefd) ;
  taille = 0 ;
  signal (SIGALRM, afficher) ;
  for (;;)
    {
      alarm (10) ;
      write (pipefd [1], buf, INCREMENT) ;
      taille += INCREMENT ;
    }
}

/*    Autre méthode pour mesurer la capacité d'un tube : remplir le
    tube au maximum. Lorsque l'écrivain est bloqué, le lecteur lit
    N octets (avec N étant choisi comme majorant de la capacité du
    tube). En réalité, le lecteur n'arrive à lire que n octets
    (n < N). La valeur n est la capacité du tube. Si n == N, alors
    un doute est permis : N n'était peut-être pas un majorant.
*/

