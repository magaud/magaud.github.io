#include <stdio.h>
#include <stdlib.h>

int max(int *t, int n)
{
    int v,i;
    v=t[0];
    for(i=1;i<n;i++)
        if (t[i]>v) v=t[i];
    return v;
}

int *nb_occurrences(int *t, int n)
{
    int l=max(t,n);
    int *u = (int *) malloc((l+1)*sizeof(int));
    int i;
    for (i=0;i<(l+1);i++) u[i]=0;   
    for (i=0;i<n;i++)
        u[t[i]]++; 
    return u;

}

void print(int *t, int n)
{
    int i;
    for(i=0;i<n;i++)
        printf("%d ",t[i]); 
    printf("\n");           
}

int *trie(int *occ, int m)
{
    int taille=0;
    int i;
    int *t2;
    int pos=0;
    for(i=0;i<m;i++) taille+=occ[i];
    t2= (int*)malloc(taille*sizeof(int));
    pos=0;
    for (i=0;i<m;i++)
        {   
            while (occ[i]!=0) { t2[pos]=i; pos++; occ[i]--;}
        }   
    return t2;
  
}


int *tri_compteur(int *t, int n)
{
    int m=max(t,n);
    int *u = nb_occurrences(t,n);
    int *t2 = trie(u,m+1);
    return t2;
}


int main()

{
    int *t;
    t=(int *)malloc(6*sizeof(int));
    t[0]=8;
    t[1]=5;
    t[2]=2;
    t[3]=3;
    t[4]=5;
    t[5]=4;
    printf("le tableau initial t : "); print(t,6);
    printf("max (t) = %d\n",max(t,6));
    
    
    printf("le tableau des occurrences  :\n");
    print(nb_occurrences(t,6), max(t,6)+1);
    printf("le tableau final (etape par etape) : "); 
    print(trie(nb_occurrences(t,6), max(t,6)+1),6);
        
    printf("le tableau final avec tri_compteur : "); 
    print(tri_compteur(t,6),6);

}
