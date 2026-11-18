
    #include <unistd.h>
    #include <stdio.h>
    #include <stdlib.h>

    #define     MAXBUF  4096

    void raler (const char *msg)
    {
        perror (msg) ;
        exit (1) ;
    }

    void copie (int s, int d)
    {
        ssize_t nr, nw ;
        char buf [MAXBUF] ;

        /* printf ("pid = %d, s = %d, d = %d\n", getpid (), s, d) ; */
        while ((nr = read (s, buf, MAXBUF)) > 0)
        {
            if ((nw = write (d, buf, nr)) != nr)
            {
                fprintf (stderr, "écrit %ld octets sur %ld\n", nw, nr) ;
                exit (1) ;
            }
        }
        if (nr == -1)
            raler ("read") ;
    }

    int main (int argc, char *argv [])
    {
        int i, n ;
        int entree, tube [2] ;

        if (argc != 2 || (n = atoi (argv [1])) <= 0)
        {
            fprintf (stderr, "usage: %s n (avec n > 0)\n", argv [0]) ;
            exit (1) ;
        }

        /*
         * Le processus pere participe a la communication.
         * => n-1 processus fils generes
         * => n processus au total (comme demande dans l'enonce)
         */

        entree = 0 ;            /* entree std au depart */

        for (i = 1 ; i < n ; i++)
        {
            if (pipe (tube) == -1)
                raler ("pipe") ;

            /*
             * A ce niveau :
             * pipe1 = le tube qui fournit des donnees au processus "i"
             *  (pipe1 [0] seulement)
             * tube = le tube dans lequel le processus "i" ecrit ses donnees
             *  (tube [0] et tube [1])
             */

            switch (fork ())
            {
                case -1 :
                    raler ("fork") ;

                case 0 :
                    if (close (tube [0]) == -1) raler ("fils: close tube [0]") ;
                    copie (entree, tube [1]) ;
                    if (close (entree) == -1)   raler ("fils: close entree") ;
                    if (close (tube [1]) == -1) raler ("fils: close tube [1]") ;
                    exit (0) ;
            
                default :
                    if (close (entree) == -1)   raler ("pere: close entree") ;
                    if (close (tube [1]) == -1) raler ("pere: close tube [1]") ;
                    entree = tube [0] ;
            }
        }

        copie (entree, 1) ;

        exit (0) ;
    }


