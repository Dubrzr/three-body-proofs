# looks up bibliographic references on Crossref
import json,urllib.request,urllib.parse,time
Q=['Moeckel Spiralling invariant manifolds 1987','Moeckel Chaotic dynamics near triple collision 1989','Devaney Structural stability of homothetic solutions of the collinear n-body problem 1979',
'McGehee A stable manifold theorem for degenerate fixed points with applications to celestial mechanics 1973','McGehee Triple collision in the collinear three-body problem 1974',
'Guardia Martin Seara Oscillatory motions for the restricted planar circular three body problem 2016','Neishtadt The separation of motions in systems with rapidly rotating phase 1984',
'Katok Hasselblatt Introduction to the Modern Theory of Dynamical Systems 1995','Albouy The symmetric central configurations of four equal masses 1996','Moczurad Zgliczynski Central configurations in planar n-body problem with equal masses for n=5,6,7 2019',
'Baldoma Fontich Martin Invariant manifolds of parabolic fixed points (I). Existence and dependence on parameters 2020','Boldo Lelay Melquiond Coquelicot: A User-Friendly Library of Real Analysis for Coq','Martin-Dorel Melquiond Proving Tight Bounds on Univariate Expressions with Elementary Functions in Coq','Li Liao More than six hundred new families of Newtonian periodic planar collisionless three-body orbits 2017']
out=open('refs/trouve.txt','w',encoding='utf8')
for q in Q:
    u='https://api.crossref.org/works?rows=3&select=DOI,title,author,issued,container-title&query.bibliographic='+urllib.parse.quote(q)
    try:
        d=json.load(urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':'refs-check'}),timeout=60))
        for it in d['message']['items']: out.write('%s | %s | %s | %s | %s\n'%(it.get('DOI'),(it.get('title') or [''])[0][:100],','.join(a.get('family','') for a in it.get('author',[]))[:60],it.get('issued',{}).get('date-parts',[['']])[0][0],(it.get('container-title') or [''])[0][:50]))
    except Exception as e: out.write('ERR %s %s\n'%(q[:40],e))
    out.write('--\n'); time.sleep(1)
out.close()
