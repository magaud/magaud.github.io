#include <sys/types.h>
#include <unistd.h>
#include <sys/wait.h>
#include <stdlib.h>
#include <stdio.h>

int main (int argc, char **argv)
{
        int i ;
        int pid ;
        int status ;
        int n ;

        if( argc != 2 || (n = atoi (argv [1]))<=0 )
        {
                fprintf( stderr, "Usage: %s <n>\n", argv[0] );
                exit( 1 );
        }

        for (i = 0 ; i < n ; i++)
        {
                switch( (pid = fork()) )
                {
                        case -1:
                                perror("fork");
                        case 0:
                                /* fils */
                                printf ("Je suis le processus %d\n", getpid ()) ;
                                exit (i & 0xff) ;
                }
        }

        for (i = 0 ; i < n ; i++)
        {
                pid = wait (&status) ;
                if( WIFEXITED(status) )
                        printf ("Fin du processus %d, retour = %d\n", pid, WEXITSTATUS(status) ) ;
                else
                        printf ("Fin du processus %d, mort violente\n", pid );
        }
        return( 0 );
}

