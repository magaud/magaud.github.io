#include<stdio.h>
#define N 10

typedef struct stas
{ int t[N];
  int n;} tas;

int racine(tas x, int i)
{return i;}

int etiquette(tas x, int i)
{return x.t[i];}

int is_vide(tas x, int i)
{return (i==0);}

int ag(tas x, int i)
{
  if (2*i<=x.n) return (2*i); else return 0;
}

int ad(tas x, int i)
{
  if(2*i+1<=x.n) return (2*i+1); else return 0;
}

int pere(tas x, int i)
{return (i/2); }

void print(tas x, int i)
{
  if (!is_vide(x,i))
    {
      print(x,ag(x,i));
      if (i!=0) printf("%d ", etiquette(x,i));
      print(x,ad(x,i));
    }
}


void insertion(tas *x, int i)
{
  if (x->n<N)
    {
      x->n++;     
      x->t[x->n]=i;

      int j=x->n;

      while((j!=1)&&(etiquette(*x,j)<etiquette(*x,pere(*x,j))))
	{
	  int tmp=x->t[j];
	  x->t[j]=x->t[pere(*x,j)];
	  x->t[pere(*x,j)]=tmp; 
	  j=pere(*x,j);
	}
    }
  else printf("structure pleine");
}

int min(int a, int b)
{
  if (a<b) return a; else return b;
}

void suppression_min(tas *x)
{
  x->t[1]=x->t[x->n];
  x->n--;
  int j;
  
  while ((!(is_vide(*x,ag(*x,j))&&is_vide(*x,ad(*x,j))))

	 &&((etiquette(*x,j)>etiquette(*x,ag(*x,j)))||(etiquette(*x,j)>etiquette(*x,ad(*x,j)))))
    {
      if (etiquette(*x,ag(*x,j))>etiquette(*x,ad(*x,j)))
	{
	  int tmp=etiquette(*x,ad(*x,j));
	  x->t[ad(*x,j)]=x->t[j];
	  x->t[j]=tmp;
	}	   
      else
	{
	  int tmp=etiquette(*x,ag(*x,j));
	  x->t[ag(*x,j)]=x->t[j];
	  x->t[j]=tmp;
	}
    }

}


int main()
{
  tas x;
  int i;
  x.t[0]=-1;x.n=5;
  for(i=1;i<=5;i++) x.t[i]=3*i;
  print(x,1);printf("\n");
  insertion(&x,1);
  print(x,1); printf("\n");
  suppression_min(&x);
  print(x,1); printf("\n");
  suppression_min(&x);
  print(x,1); printf("\n");

  return 0;
}
