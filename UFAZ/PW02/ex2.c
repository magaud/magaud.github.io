  #include <stdio.h>
    #include <stdlib.h>
    #include <sys/types.h>
#include<unistd.h>

    #define     NBLIGNES        10
    #define     BLOC            4096

    int main (int argc, char *argv [])
    {
        extern char *optarg ;
        FILE *fp ;
        int nblignes ;                  /* nombre de lignes desire */
        int nb_backslash_n ;            /* nombre de \n reconnus */
        off_t offset ;                  /* la ou on en est dans le fichier */
        char bloc [BLOC] ;                      /* un bloc lu a la fin du fichier */
        int errflg ;
        int i, c ;

        errflg = 0 ;
        nblignes = NBLIGNES ;           /* par defaut */
        while ((c = getopt (argc, argv, "n:")) != EOF)
            switch (c)
            {
                case 'n' :
                    nblignes = atoi (optarg) ;
                    break ;
                default :
                    errflg++ ;
            }

        if (errflg || optind != argc - 1)
        {
            fprintf (stderr, "usage: %s [-n <nblignes>] fichier\n", argv [0]) ;
            exit (1) ;
        }

        fp = fopen (argv [optind], "r") ;
        if (fp == NULL)
        {
            perror ("fopen") ;
            exit (1) ;
        }

        if (fseek (fp, 0, SEEK_END) == -1)
        {
            perror ("fseek") ;
            exit (1) ;
        }
        offset = ftell (fp) ;           /* nb d'octets dans le fichier */
        nb_backslash_n = 0 ;

        /*
         * On boucle tant qu'on n'a pas le bon nombre de lignes
         */

        while (offset > 0 && nb_backslash_n <= nblignes)
        {
            /*
             * Deplacement dans le fichier et lecture du bloc
             */

            offset -= BLOC ;
            if (offset < 0)
                offset = 0 ;

            if (fseek (fp, offset, SEEK_SET) == -1)
            {
                perror ("fseek") ;
                exit (1) ;
            }

            /*
             * On ne peut pas lire BLOC caracteres d'un coup avec fread :
             * s'il n'y a pas assez de caracteres, fread renvoie une
             * erreur.
             */

            i = 0 ;
            while (i < BLOC && (c = getc (fp)) != EOF)
                bloc [i++] = c ;

            /*
             * Comptage des \n dans le bloc
             */

            for ( /* i = i */ ; i >= 0 ; i--)
            {
                if (bloc [i] == '\n')
                {
                    nb_backslash_n++ ;
                    if (nb_backslash_n >= nblignes + 1)
                        break ;
                }
            }

            if (i >= 0)
                offset += i + 1 ;               /* on a trouve */
        }
       /*
         * On a trouve un \n ou le debut du fichier. Il faut donc
         * afficher tout ce qui est entre offset et la fin du fichier.
         */

        if (fseek (fp, offset, SEEK_SET) == -1)
        {
            perror ("fseek") ;
            exit (1) ;
        }

        while ((c = getc (fp)) != EOF)
            putchar (c) ;

        exit (0) ;
    }

