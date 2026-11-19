#include <iostream> 
using namespace std;

#define N 10
/* Q1 */
int puiss_it(int x, int n)
{
  int i;
  int res=1;
  for (i=1;i<=n;i++)
    res*=x;
    return res;
}
/* Q2 */
int puiss_rec(int x, int n)
{
  if (n==0) return 1; else return x*(puiss_rec(x, n-1));
}
/* Q3 */
int puiss_dicho(int x, int n)
{
  if (n==0) return 1;
  else 
    if (n%2==0) 
      {
	return puiss_dicho(x*x,n/2);
      }
    else 
      {
	return x*puiss_dicho(x, n-1);
      }
}
/* Q4 */
int puiss_dicho2(int x, int n)
{
  if (n==0) return 1;
  else 
    if (n%2==0) 
      {
	int cr = puiss_dicho2(x, n/2);
	return cr*cr;
      }
    else 
      {
	return x*puiss_dicho2(x, n-1);
      }
}
/* Q5 */

int *tableau_puissances(int n)
{
  int *t=new int[n];
  t[0]=1;
  for (int i=1; i<n;i++) 
    t[i]=t[i-1]*2;
  return t;  
}
/* Q6 */
int somme_puiss(int n)
{
  int *t=tableau_puissances(n+1);
  int r=0;
  for (int i=0;i<n+1;i++)
    r+=t[i];
  return r;  
}
/* Q7 */
int somme2_puiss(int n)
{
  int p2 = 1;
  int r=0;
  for (int i=0;i<n+1;i++)
    {
      r+=p2;
      p2*=2;
    }
  return r;
}

void affiche(int *t, int n)
{
  for (int i=0;i<n;i++)
    cout<<t[i]<<",";
}

int main()
{
  cout<<"tests - puissances de 2 -"<<endl;
  cout<<"iteratif     : 2^"<<N<<"="<<puiss_it(2,N)<<endl;
  cout<<"rec. simple  : 2^"<<N<<"="<<puiss_rec(2,N)<<endl;
  cout<<"rec. (x^2)^n : 2^"<<N<<"="<<puiss_dicho(2,N)<<endl;
  cout<<"rec. (x^n)^2 : 2^"<<N<<"="<<puiss_dicho2(2,N)<<endl;
  cout<<"tableau puissances (jusqu'a "<<N<<") : ";
  affiche(tableau_puissances(N), N);
  cout<<endl;
  cout<<"somme  puissances (<= "<<N<<") jusqu'a "<<puiss_rec(2,N)<<": "<<somme_puiss(N)<<endl;
  cout<<"somme2 puissances (<= "<<N<<") jusqu'a "<<puiss_rec(2,N)<<": "<<somme2_puiss(N)<<endl;

  cout<<"somme  puissances (<= "<<2<<") jusqu'a "<<puiss_rec(2,2)<<": "<<somme_puiss(2)<<endl;
  cout<<"somme2 puissances (<= "<<2<<") jusqu'a "<<puiss_rec(2,2)<<": "<<somme2_puiss(2)<<endl;


  cout<<"somme  puissances (<= "<<1<<") jusqu'a "<<puiss_rec(2,1)<<": "<<somme_puiss(1)<<endl;
  cout<<"somme2 puissances (<= "<<1<<") jusqu'a "<<puiss_rec(2,1)<<": "<<somme2_puiss(1)<<endl;

  return 0;

}
