
    #include <stdio.h>

    #define     MAXBUF  1024

    void copie (int s, int d)
    {
        int n ;
        char buf [MAXBUF] ;

        while ((n = read (s, buf, MAXBUF)) > 0)
        {
            if (write (d, buf, n) != n)
            {
                perror ("cannot write") ;
                exit (0) ;
            }
        }
        if (n != 0)
        {
            perror ("cannot read") ;
            exit (0) ;
        }
    }

    int main (void)
    {
        int pipefd [2] ;

        pipe (pipefd) ;
        if (fork () == 0)
        {
            close (pipefd [1]) ;        /* seul "close" absolument necessaire */
            close (0) ;
            copie (pipefd [0], 1) ;
            close (1) ;
            close (pipefd [0]) ;
            exit (0) ;
        }
        else
        {
            close (pipefd [0]) ;
            close (1) ;
            copie (0, pipefd [1]) ;
            close (0) ;
            close (pipefd [1]) ;
            exit (0) ;
        }
    }
