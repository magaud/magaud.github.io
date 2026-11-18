#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const char ref [8] = { 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef} ;

struct entete
{
  size_t taille ;
  char canari [sizeof ref] ;
} ;

void *mon_malloc (size_t taille)
{
  size_t nt ;
  struct entete *e ;
  char *p ;
  
  nt = sizeof (struct entete) + taille + sizeof ref ;
  e = malloc (nt) ;
  e->taille = taille ;
  memcpy (e->canari, ref, sizeof ref) ;
  p = (char *) (e + 1) ;
  memcpy (p + taille, ref, sizeof ref) ;
  return p ;
}

void mon_free (void *p)
{
  struct entete *e ;
  
  e = ((struct entete *) p) - 1 ;
  if (memcmp (e->canari, ref, sizeof ref) != 0)
    {
      fprintf (stderr, "%p: canari de début corrompu\n", p) ;
      // exit (1) ;
    }
  if (memcmp (((char *) p) + e->taille, ref, sizeof ref) != 0)
    {
      fprintf (stderr, "%p: canari de fin corrompu\n", p) ;
      // exit (1) ;
    }
  free (e) ;
}

int main (int argc, char *argv [])
{
  char *p [4] ;
  int i ;
  
  for (i = 0 ; i < 4 ; i++)
    {
      p [i] = mon_malloc (10) ;
      printf ("p [%d] = %p\n", i, p [i]) ;
    }
  
  // on ne touche pas à p [0]
  
  // p [1] : corrompu au début
  p [1] [-1] = 0 ;
  
  // p [2] : corrompu à la fin
  p [2] [10] = 0 ;
  
        // p [3] : corrompu au début et à la fin
  p [3] [-1] = 0 ;
  p [3] [10] = 0 ;
  
  for (i = 0 ; i < 4 ; i++)
    {
      printf ("free (p [%d]) = %p\n", i, p [i]) ;
      mon_free (p [i]) ;
    }
  
  return 0 ;
}

