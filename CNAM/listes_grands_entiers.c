#include<stdio.h>
#include<stdlib.h>
#define N 100

typedef struct liste
{
  int x;
  struct liste *suivant;
} Sliste, *Liste;

Sliste *vide()
{ return (NULL); }

Sliste *cons(int v, Sliste *l)
{
  Sliste *m=(Sliste *)malloc(sizeof(Sliste));
  m->x=v;
  m->suivant=l;
  return m;
}

void print(Sliste *l)
{
  while (l!=NULL)
    {
      printf("%d ",l->x);
      l=l->suivant;
    }
  printf("\n");
}

// Q1 : ecrire la version récursive de la fonction d'affichage : print
void print2(Sliste *l)
{
  if (l!=NULL)
    {
      printf("%d ",l->x);
      print2(l->suivant);
    }
}

// Q2 : ecrire une fonction qui vérifie que tous les nombres de la liste sont positifs (version iterative)
int opp_test (Sliste *l)
{ int pos=1;
  while ((l!=NULL)&&(pos!=0))
    {
      if (l->x<0) 
	{pos=0;}
      l=l->suivant;
    }
  return pos;
}

// Q2bis : ecrire une fonction qui calcule l'opposé de tous les nombres de la liste (version recursive)
void opp (Sliste *l)
{ if (l!=NULL)
    {l->x=-l->x;
      opp(l->suivant);}
}


// Q3 : ecrire une fonction recursive qui calcule le produit de tous les elements de la liste
// on arrêtera le calcul si l'on rencontre un 0.
int produit(Sliste *l)
{ if (l==NULL) 
    return 1; 
  else
    if (l->x==0) return 0; 
    else return (l->x*produit(l->suivant)); 
}

// Q4 : addition de 2 nombres representes sous forme de listes 
// On considere que les nombres sont representes avec le poids faible d'abord (le contraire de la notation habituelle)

Sliste *addition_avec_retenue(Sliste *a, Sliste *b, int r)
{
  if ((a!=NULL)&&(b!=NULL))
    { int val_c = a->x+b->x+r;
      r=val_c/N;
      val_c = val_c % N;
      printf("test : %d, %d\n",r,val_c);
      return cons(val_c,addition_avec_retenue(a->suivant,b->suivant,r));
    }
  if ((a==NULL)&&(b==NULL)) {if (r!=0) return cons(r,NULL); else return NULL;}
  if(a==NULL)
    {
      if (r!=0) return cons(r+b->x,b->suivant); else return b;
    } 
  else 
    {
      if (r!=0) return cons(r+a->x,a->suivant); else return a;
    }
  
}

// Q5 : addition de 2 nombres (avec les poids fort d'abord cette fois-ci)
// On considere maintenant que les nombres sont representes avec le poids fort d'abord (comme en base 10)
// TODO (a la place, on ecrit (5 ?) exemples correspondant aux 5 cas de figure possibles pour les donnees

// Q6 : valeur d'un grand nombre (quand les mots de poids faible sont en premiers)
// attention : il y a risque probable de debordement de capacite. c'est juste pour les tests
int puissance(int x, int n)
{
  if (n==0) return 1; else return x*(puissance(x,n-1));
} 

int valeur(Sliste *l)
{
  int p=0;
  int acc=0;
  while (l!=NULL)
    {
      acc=acc*N+l->x;
      l=l->suivant;
    }
  return acc;
}

Sliste *addition (Sliste *a, Sliste*b)
{

  return (addition_avec_retenue(a,b,0));
}

// Q? : ecrire une fonction de retournement des nombres (ajout_fin, puis reverse)
Sliste* ajout_fin(Sliste *l, int u)
{
  if (l==NULL) return (cons(u,l));
  else return (cons(l->x, (ajout_fin(l->suivant,u))));
}

Sliste* reverse (Sliste *l)
{
  if (l==NULL) return NULL;
  else
    return (ajout_fin(reverse(l->suivant), l->x));
}

int main()
{
  Sliste *v = NULL;
  Sliste *w = cons(1,v);
  Sliste *h = NULL;
  Sliste *a=NULL;
  Sliste *b=NULL;
  Sliste *c=NULL;
  v=cons(8,v);
  v=cons(6,v);
  v=cons(3,v);
  print(v);
  printf("produit = %d\n", produit(v));
  printf("opp ?\n");
  opp(v); 
  printf("produit = %d\n", produit(v));
  opp(v);
  printf("produit = %d\n", produit(v));
  h=ajout_fin(NULL, 0);
  h=cons(3,h);
  printf("h=");print(h);
  printf("h0=");print(h);
  h=reverse(h);
  printf("hr=");print(h);
  printf("suite :");
  w=ajout_fin(w, 5);
  printf("w=");print(w);  
  w=reverse(w);
  printf("w(reverse)=");print(w);  
  v=reverse(v);
  printf("v(reverse)=");print(v);  
  v=reverse(v);
  printf("v=");print2(v);printf("\n");

  a=cons(5,cons(94,cons(14,NULL)));

  b=cons(1,cons(15,cons(56,NULL)));
  printf("a= ");print(a);printf("\n");
  printf("b= ");print(b);printf("\n");
  c=addition(reverse(a),reverse(b));
  printf("c (70970) = ");print(reverse(c));printf("\n");
  printf("valeur effective = %d\n", valeur(reverse(c)));
}
