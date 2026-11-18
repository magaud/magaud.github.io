 #include <unistd.h>
    #include <stdio.h>
    #include <signal.h>

    #define     NTAB(t) ((int) (sizeof (t)/sizeof (t)[0]))

    // on peut aussi utiliser strsignal(3) ou psignal(3)
    struct
    {
        int signo ;
        char *signame ;
    } tab [] =
    {
        /* la plupart des signaux POSIX */
        { SIGABRT,      "Process abort signal", },
        { SIGALRM,      "Alarm clock", },
        { SIGBUS,       "Bus error", },
        { SIGCHLD,      "Child process terminated or stopped", },
        { SIGCONT,      "Continue if stopped", },
        { SIGFPE,       "Floating point exception", },
        { SIGHUP,       "Hang up", },
        { SIGILL,       "Illegal instruction", },
        { SIGINT,       "Interrupt", },
        { SIGKILL,      "Kill", },      // celui-la, pas moyen de l'attraper
        { SIGPIPE,      "Write on a pipe with no one to read it", },
        { SIGQUIT,      "Quit", },
        { SIGSEGV,      "Segmentation violation", },
        { SIGSTOP,      "Stop signal", },
        { SIGSYS,       "Bad argument to system call", },
        { SIGTERM,      "Software termination signal from kill", },
        { SIGTRAP,      "Trace trap", },
        { SIGTSTP,      "Interactive stop signal", },
        { SIGTTIN,      "Background process attempting read", },
        { SIGTTOU,      "Background process attempting write", },
        { SIGURG,       "Urgent condition on IO channel", },
        { SIGUSR1,      "User defined signal 1", },
        { SIGUSR2,      "User defined signal 2", },
        { SIGVTALRM,    "Virtual timer alarm", },
        { SIGWINCH,     "Window resize", },     /* Pas POSIX, mais rigolo */
    } ;

   void f (int signo)
    {
        int i ;

    #ifdef EXERCICE2
        signal (signo, f) ;
    #endif

        for (i = 0 ; i < NTAB (tab) ; i++)
            if (tab [i].signo == signo)
            {
                printf ("%s\n", tab [i].signame) ;
                break ;
            }
    }

    int main (void)
    {
        int i ;

        for (i = 0 ; i < NTAB (tab) ; i++)
            signal (tab [i].signo, f) ;
        
    #ifdef EXERCICE2
        for ( ; ; )
    #endif
            pause () ;

        return 0 ;
    }

