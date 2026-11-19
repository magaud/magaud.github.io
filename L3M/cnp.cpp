#include <iostream> 
using namespace std;

/* Q1 */

int fact_iter(int n)
{
  int r=1,i;
  for (i=1;i<=n;i++)
    r*=i;
  return r;
}

int C_direct(int n, int p)
{
  // attention tester p <= n
  int q = fact_iter(n);
  int r = fact_iter(p) * fact_iter(n-p);
  return (q/r);
}

int C_rec(int n, int p)
{
  if ((p==0) || (p==n)) return 1;
  return C_rec(n-1,p)+C_rec(n-1,p-1);
}

int *triangle(int ligne)
{
  int *t = new int[ligne+1];
  for (int i=0; i<=ligne;i++)
    t[i] = C_rec(ligne,i);
  return t;
}


int main()

{
  int n=4,p;
  cout<<"cnp"<<endl;
  cout<<"fact("<<0<<") = "<<fact_iter(0)<<endl;
  cout<<"fact("<<1<<") = "<<fact_iter(1)<<endl;
  cout<<"fact("<<n<<") = "<<fact_iter(n)<<endl;
  n=1;
  p=1;
  cout<<"C("<<n <<","<<p <<") = "<<C_direct(n,p)<<" et aussi "<<C_rec(n,p)<<endl;
  n=4;
  p=1;
  
  cout<<"C("<<n <<","<<p <<") = "<<C_direct(n,p)<<" et aussi "<<C_rec(n,p)<<endl;
  n=4;
  p=2;
  
  cout<<"C("<<n <<","<<p <<") = "<<C_direct(n,p)<<" et aussi "<<C_rec(n,p)<<endl;
  n=4;
  p=3;  
  cout<<"C("<<n <<","<<p <<") = "<<C_direct(n,p)<<" et aussi "<<C_rec(n,p)<<endl;

  cout<<"triangle de Pascal"<<endl;
  n=7;
  int *tp=triangle(n);
  for (int i=0; i<=n; i++)
    cout <<tp[i]<<" ";
  cout<<endl;
  return 0;
}
