#include <iostream>
using namespace std;

#define B 0
#define W 1
#define R 2
#define NB_VALS 3

/* --- Q1 (2 points pour le tableau dynamique + 1 point pour le random) --- */
int * initialise(int *v) 
{ 
  int n;
    cout<<"Taille du tableau ? ";
  cin>>n;
  
  int *t = new int[n];

  srand(time(NULL));

  for(int i=0; i<n; i++)
    t[i]= rand()% NB_VALS;
  *v=n;
  return t;
}

void print_tab(int *t, int n)
{
  cout<<"| ";
  for(int i=0; i<n; i++)
    if (t[i]==B) {cout<<"B ";}
    else     if (t[i]==W) {cout<<"W ";}
    else     {cout<<"R ";}
  cout<<"|";
}

/* --- Q2 (2 points + 1 point si pas de return au milieu du for) --- */

bool seulement_3_valeurs(int *tab, int n)
{
  bool b= true;
  for (int i=0; i < n && b; i++)
    b = (tab[i]==B || tab[i]==W || tab[i]==R);
  return b;

}

/* --- Q3 (2 points - c'est facile !) --- */
int compteVal(int *tab, int n, int val)
{
  int c=0;
  for (int i=0; i<n; i++)
    {
      if (tab[i]==val) c++;
    }
  return c;
}

/* --- Q4 (2 points - initialisation + remplissage) ---- */
int *produitTableauTrie(int *tab, int n)
{
  int b=compteVal(tab,n,B);
  int w=compteVal(tab,n,W);
  int r=compteVal(tab,n,R);
  int *res = new int[n];
  for(int i=0;i<b;i++) res[i]=B;
  for(int i=0;i<w;i++) res[b+i]=W;
  for(int i=0;i<r;i++) res[b+w+i]=R;
  return res;
}

/* --- Q5 (2 points - c'est facile + 1 point pour le test i!=j) ---- */

void echange(int t[], int i, int j)
{
  if (i!=j)
    {
      int tmp=t[i]; 
      t[i]=t[j]; 
      t[j]=tmp;
    }
}

/* --- Q6 (4 points, un par variable + un pour le test) ---- */
/*
i indice courant
b premiere position dont on ne sait pas si elle contient un B ou non
(toutes les possitions precedentes contiennent un b)
r premiere position qui contient un R ainsi que les suivantes

test : i < r (on arrete quand on entre dans la zone ou l'on est sur qu'il n'y a que des R

*/

/* --- Q7 (4 points - initialisation + 1 point par branche) --- */
void drapeau_hollandais(int *t,int n)
{
  int i=0;
  int b=0;
  int r=n;
  while (i<r)
    {
      if (t[i]==B) {echange(t,i,b); b++; i++; }
      else if (t[i]==W) {i++;}
      else {echange(t, i, r-1); r--; }
    }
}

int main()
{
  cout<<"-- Drapeau hollandais (CC octobre 2013 - L3M Algo et SD --\n";
  int n;
  int *t =initialise(&n);

  print_tab(t,n);
  cout<<"\n";

  if (seulement_3_valeurs(t,n)) cout<<"seulement 3 valeurs : ok\n"; else cout<<"pas ok\n";

  cout<<"Nb de B = "<<compteVal(t,n,B)<<"\n";
  cout<<"Nb de W = "<<compteVal(t,n,W)<<"\n";
  cout<<"Nb de R = "<<compteVal(t,n,R)<<"\n";

  cout<<"-- tri par la version simple (comptage) --\n";
  print_tab(produitTableauTrie(t,n),n);
  cout<<"\n";
  cout<<"-- tableau initial (rappel) --\n";
  print_tab(t,n);
  cout<<"\n";
  cout<<"-- tri par l'algorithmique classique du drapeau hollandais ---\n";
  drapeau_hollandais(t,n);
  print_tab(t,n);
  cout<<"\n";
  return 0;
}

