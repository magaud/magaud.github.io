#include <stdio.h> 
#include <string.h>

#include <stdlib.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/wait.h>

#define CHECK(x)				\
  do {						\
    if (!(x)) {						  \
      fprintf(stderr, "%s:%d: ", __func__, __LINE__);	  \
      perror(#x);					  \
      exit(EXIT_FAILURE);				  \
    }							  \
  } while (0)


int main( int argc, char **argv)
{
  
  if( argc != 2 )
    {
      fprintf( stderr, "usage: %s <login>\n", argv[0] );
      exit( 1 );
    }
  
  int p[2];
  
  CHECK( pipe(p) == 0 );
  
  int pid1;
  CHECK( (pid1 = fork()) != -1 );
  if( pid1 == 0 )
    {
      // premier fils : "ps eaux |"
      
      close(1);
      dup(p[1]);
      close(p[0]);
      execlp( "ps", "ps", "eaux", NULL );
      perror("");
      exit( 1 );
    }
  
  int pid2;
  CHECK( (pid2 = fork()) != -1 );
  if( pid2 == 0 )
    {
      // deuxième fils : "| grep "^argv[1] " >/dev/null"
      
      close(0);
      dup(p[0]);
      close(p[1]);
      
      close(1);
      open( "/dev/null", O_WRONLY );
      
      char *s = malloc( strlen(argv[1])+3 );
      sprintf( s, "^%s ", argv[1] );
      
      execlp( "grep", "grep", s, NULL );
      perror("");
      exit( 1 );
    }
  // père
  close(p[0]);
  close(p[1]);
  int status1, status2;
  wait(&status1);
  wait(&status2);
  
  if( WIFEXITED(status1) && WEXITSTATUS(status1)==0 && WIFEXITED(status2) && WEXITSTATUS(status2)==0 )
    {
      char *s=" est connecté\n";
      write( 1, argv[1], strlen(argv[1]) );
      write( 1, s, strlen(s) );
    }
  
  return( 0 );
  
}

