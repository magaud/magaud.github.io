
    #include <stdio.h>
    #include <stdlib.h>
    #include <unistd.h>
    #include <sys/time.h>

    void erreur (char *msg)
    {
        perror (msg) ;
        exit (1) ;
    }

    int main (int argc, char *argv [])
    {
        struct timeval tv1, tv2 ;

        if (argc != 2)
        {
            fprintf (stderr, "usage: %s <repertoire>\n", argv [0]) ;
            exit (1) ;
        }

        if (gettimeofday (&tv1, NULL) == -1)
            erreur ("gettimeofday 1") ;
        printf ("debut : %ld,%06ld sec\n", tv1.tv_sec, tv1.tv_usec) ;

        /* un appel à fork est nécessaire car pas de retour après exec() */
        switch (fork ())
        {
            case -1 :
                erreur ("fork") ;
            case 0 :
                execlp ("ls", "ls", "-l", argv [1], NULL) ;
                erreur ("execlp") ;
            default :
                if (wait (NULL) == -1)
                    erreur ("wait") ;
        }

        if (gettimeofday (&tv2, NULL) == -1)
            erreur ("gettimeofday 2") ;
        printf ("fin   : %ld,%06ld sec\n", tv2.tv_sec, tv2.tv_usec) ;

        /*
         * Il faudrait en toute rigueur faire une différence exacte
         * en tenant compte des micro-secondes, mais ce n'est pas
         * l'essentiel de cet exercice qui vise plutôt à faire prendre
         * conscience de l'intérêt de fork quand on utilise exec.
         * On se contente donc d'une différence approximative.
         */

       if (tv2.tv_sec == tv1.tv_sec)
            printf ("diff = %ld micro-sec\n", tv2.tv_usec - tv1.tv_usec) ;
        else printf ("diff (approx) = %ld sec\n", tv2.tv_sec - tv1.tv_sec) ;
    }

