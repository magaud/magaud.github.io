
#include <sys/types.h>
#include <unistd.h>
#include <sys/wait.h>
#include <stdlib.h>
#include <stdio.h>

int main (void)
{
        int pid ;
        int status ;

        switch( (pid = fork()) )
        {
            case -1:
                perror("fork");
                exit(-1);
            case 0:
                /* fils */
                printf ("fils: pid fils = %d\n", getpid ()) ;
                printf ("fils: pid pere = %d\n", getppid ()) ;
                exit (getpid () % 10) ;
            default:
                /* pere */
                printf ("pere: pid fils = %d\n", pid) ;
                wait (&status) ;
                if( WIFEXITED(status) )
                    printf ("pere: code retour = %d\n", WEXITSTATUS(status) );
                else
                    printf ("pere: mort violente du fils\n" );
                exit (0) ;
        }

        /* on n'arrive jamais a ce point */
}


