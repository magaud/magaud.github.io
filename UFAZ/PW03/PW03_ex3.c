int getchar2 (void)
{
  static unsigned char buf [MAXBUF] ;
  static int ncar ;
  static char *p ;
  
  if (ncar == 0)
    {
      ncar = read (0, buf, MAXBUF) ;
      p = buf ;
    }
  
  return (ncar-- > 0) ? *p++ : EOF ;
}

