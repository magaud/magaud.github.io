#define N 100
#include <stdio.h>
#include <string.h>

int main (void)
{
  char line1[N], line2[N];
  
  fgets (line1, sizeof line1, stdin) ;
  strncpy(line2,line1,N);
  puts (line2) ;
  printf("size (long) = %lu\n",strlen(line2));
  printf("or size (int)  = %d\n",(int)strlen(line2));
  
  return 0;
}


