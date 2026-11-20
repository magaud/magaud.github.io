let rec kpower a n f = 
  if n==0 
  then f 1
  else if (n mod 2)==0 
  then kpower (a*a) (n/2) (fun r -> f r)
  else kpower a (n-1) (fun r -> f (r*a));;
