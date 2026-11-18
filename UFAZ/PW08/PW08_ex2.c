
    #include <stdio.h>
    #include <sys/types.h>
    #include <sys/fcntl.h>
    #include <sys/times.h>
    #include <unistd.h>

    main (int argc, char *argv [])
    {
        int pid ;
        struct tms buf ;
        long hz ;

        pid = fork () ;
        switch (pid)
        {
            case -1 :                   /* erreur */
                perror ("cannot fork") ;
                exit (1) ;
                break ;
            case 0 :                    /* fils */
                close (1) ;
                if (open ("/dev/null", O_WRONLY) != 1)
                {
                    perror ("cannot open /dev/null") ;
                    exit (1) ;
                }
                execl ("/bin/ls", "ls", argv [1], NULL) ;
                perror ("cannot exec") ;
                exit (1) ;
            default :                   /* père */
                if (wait ((int *) 0) != pid)
                {
                    perror ("cannot wait child") ;
                    exit (1) ;
                }
                times (&buf) ;
                hz = sysconf (_SC_CLK_TCK) ;
                printf ("u : %f, s : %f\n",
                            (double) buf.tms_cutime / hz,
                            (double) buf.tms_cstime / hz) ;
        }
        exit (0) ;
    }


