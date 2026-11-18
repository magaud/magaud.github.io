  #include <unistd.h>
    #include <stdio.h>
    #include <stdlib.h>
    #include <string.h>

    void raler (char *msg)
    {
        perror (msg) ;
        exit (1) ;
    }

    void redir_exec (int fdin, int fdout, char *a0, char *a1)
    {
        if (fdin != -1)
        {
            dup2 (fdin, 0) ;
            close (fdin) ;
        }
        if (fdout != -1)
        {
            dup2 (fdout, 1) ;
            close (fdout) ;
        }
        execlp (a0, a0, a1, NULL) ;
        perror ("execlp") ;
    }

    /** genere un fils eventuel, redirige entree/sortie std si besoin et execlp
     *
     * dofork: 1 s'il faut faire un fils
     * fdin, fdout: descripteur à rediriger, ou -1 si pas de redirection
     * a0, a1 : arguments (on se limite arbitrairement à 2)
     */
 void executer (int dofork, int fdin, int fdout, char *a0, char *a1)
    {
        if (dofork)
        {
            switch (fork ())
            {
                case -1 :
                    raler ("fork") ;
                case 0 :
                    redir_exec (fdin, fdout, a0, a1) ;
                    exit (0) ;
                default :
                    if (fdin != -1)
                        close (fdin) ;
                    if (fdout != -1)
                        close (fdout) ;
                    break ;
            }
        }
        else redir_exec (fdin, fdout, a0, a1) ;
    }

    int main (int argc, char *argv [])
    {
        char *user ;
        char *grepuser ;
        int ps_to_grep [2], grep_to_wc [2] ;

        switch (argc)
        {
            case 1 :
                user = getenv ("USER") ;
                if (user == NULL)
                {
                    fprintf (stderr, "variable USER non trouvee\n") ;
                    exit (1) ;
                }
                break ;
            case 2 :
                user = argv [1] ;
                break ;
            default :
                fprintf (stderr, "usage: %s [user]\n", argv [0]) ;
                exit (1) ;
        }

        grepuser = malloc (strlen (user) + 2) ;
        if (grepuser == NULL)
            raler ("malloc") ;
        sprintf (grepuser, "^%s", user) ;

        if (pipe (ps_to_grep) == -1)
            raler ("pipe ps_to_grep") ;
        if (pipe (grep_to_wc) == -1)
            raler ("pipe grep_to_wc") ;

        executer (1, -1, ps_to_grep [1], "ps", "eaux") ;
        executer (1, ps_to_grep [0], grep_to_wc [1], "grep", grepuser) ;
        executer (0, grep_to_wc [0], -1, "wc", "-l") ;

        exit (0) ;
    }

