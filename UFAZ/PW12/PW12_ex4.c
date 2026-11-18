
    #include <stdio.h>
    #include <stdlib.h>
    #include <string.h>
    #include <fcntl.h>
    #include <unistd.h>
    #include <sys/types.h>
    #include <sys/stat.h>
    #include <sys/mman.h>

    int main (int argc, char *argv [])
    {
        int fd ;
        char *fichier ;
        size_t i, taille ;
        struct stat stbuf ;

        if (argc != 2)
        {
            fprintf (stderr, "usage: %s file\n", argv [0]) ;
            exit (1) ;
        }

        /*
         * Accès au fichier
         */


        if ((fd = open (argv [1], O_RDONLY)) == -1)
        {
            perror ("open") ;
            exit (1) ;
        }

        if (fstat (fd, &stbuf) == -1)
        {
            perror ("stat") ;
            exit (1) ;
        }
        taille = stbuf.st_size ;

        if ((fichier = mmap (NULL, taille, PROT_READ, MAP_SHARED, fd, 0)) == MAP_FAILED)
        {
            perror ("mmap") ;
            exit (1) ;
        }

        /*
         * afficher la première ligne
         */
 i = 0 ;
        while (i < taille && fichier [i] != '\n')
            putchar (fichier [i++]) ;
        putchar ('\n') ;

        /*
         * afficher la dernière ligne (même si c'est déjà la première)
         * Recherche du début de la dernière ligne :
         *      ... \n a b c \n <fin du fichier>
         *             ^
         *      ... \n a b c <fin du fichier>
         *             ^
         *      ... \n \n <fin du fichier>
         *          ^
         *
         * Dans ce qu'on demande aux étudiants, on n'est pas obligés
         * de traiter les cas extrêmes (i.e. pas de \n en fin de
         * fichier, ou fichier vide).
         * Note : mmap est refusé pour un fichier vide, donc on n'aurait
         * de toutes manières pas à prendre en compte ce cas.
         */

        i = taille - 2 ;
        while (i > 0 && fichier [i] != '\n')
            i-- ;
        if (i > 0)              /* i pointe sur \n de l'avant dernière ligne */
            i++ ;
        while (i < taille && fichier [i] != '\n')
            putchar (fichier [i++]) ;
        putchar ('\n') ;

        /*
         * Terminer l'accès au fichier
         */

        if (munmap (fichier, taille)  == -1)
        {
            perror ("munmap") ;
            exit (1) ;
        }

        if (close (fd) == -1)
        {
            perror ("close") ;
            exit (1) ;
        }

        return 0 ;
    }
