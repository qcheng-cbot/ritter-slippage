#import "layout-Two-Rates.typ": *
#let curve(zh:false) = align(center,box(width:431pt,height:142pt,{
 let x(a) = 45pt + a/0.65*363pt
 let y(a) = 90pt - a*4850pt
 let txt(a,b,z,clr:steel,s:8pt)=place(left,dx:a,dy:b,text(font:cjk,size:s,fill:clr,z))
 let ln(a,b,c,d,cl:stroke,r:0.5pt)=place(left,line(start:(a,b),end:(c,d),stroke:r+cl))
 for v in (-0.005,0,0.005,0.010) {
   ln(x(0),y(v),x(0.65),y(v),cl:if v==0 {steel} else {stroke})
   txt(3pt,y(v)-5pt,str(v))
 }
 for j in range(7) {
   ln(x(j/10),y(0),x(j/10),y(0)+3pt,cl:steel)
   txt(x(j/10)-6pt,121pt,str(j/10))
 }
 txt(x(.65)-2pt,121pt,[$x$],clr:ink,s:9.8pt)
 txt(4pt,3pt,[$Q(x)$],clr:ink,s:10pt)
 let f(t) = {
   if t == 0 { 0 } else {
    let g=calc.sqrt(calc.sqrt(1+calc.pow(t,4)))
    8*(calc.pow(g,7)-1-calc.pow(t,4)-calc.pow(t,5)-calc.pow(t,7))/(21*calc.sqrt(2)*t*t*calc.pow(g,5))
   }
 }
 let u=0.4092321349582745
 ln(x(u),y(0),x(u),y(f(u)),cl:rust,r:.8pt)
 let nodes=range(261).map(j=>(x(j/400),y(f(j/400))))
 for i in range(260) {
   place(left,line(start:nodes.at(i),end:nodes.at(i+1),stroke:(paint:teal,thickness:1.85pt,cap:"round")))
 }
 place(left,dx:x(u)-3.5pt,dy:y(f(u))-3.5pt,circle(radius:3.5pt,fill:rust))
 txt(x(u)-44pt,6pt,if zh {[最高点  0.012664]} else [Maximum  0.012664],clr:rust,s:9pt)
}))
#let small(zh:false)=align(center,box(width:442pt,height:147pt,{
 let lab(a,b,z,clr:steel,s:8pt)=place(left,dx:a,dy:b,text(font:cjk,size:s,fill:clr,z))
 let ln(a,b,c,d,cl:stroke,r:0.55pt)=place(left,line(start:(a,b),end:(c,d),stroke:r+cl))
 let x(i)=25pt+i*12pt
 let y(k)=105pt-47pt*k
 for j in range(33) {ln(x(j),y(0),x(j),y(0)+3pt)}
 for (a,b,k) in ((0,1,-0.49),(1,31,-0.04),(31,32,1.69)) {
   let cl=if k < 0 {rust} else {teal}
   place(left,dx:x(a),dy:calc.min(y(k),y(0)),rect(width:x(b)-x(a),height:calc.abs(y(k)-y(0)),fill:cl.lighten(63%)))
   ln(x(a),y(k),x(b),y(k),cl:cl,r:2pt)
 }
 ln(x(0),y(0),x(32),y(0),cl:steel,r:0.6pt)
 for i in (0,8,16,24,32) {lab(x(i)-4pt,132pt,str(i))}
 lab(23pt,7pt,if zh {[每段速度，横轴每小格是全程的 1/32]} else [Signed rates on a clock of 32 equal ticks],clr:ink,s:9pt)
 lab(47pt,116pt,[−0.49],clr:rust,s:9.3pt)
 lab(186pt,83pt,[−0.04],clr:rust,s:9.3pt)
 lab(367pt,13pt,[+1.69],clr:teal,s:9.3pt)
 ln(37pt,127pt,45pt,122pt,cl:rust)
 if zh {
    lab(110pt,38pt,[前 31 格合计卖出的量],s:9pt)
    lab(110pt,57pt,[0.49 × 1 + 0.04 × 30 = 1.69],clr:rust,s:10pt)
    lab(306pt,55pt,[最后 1 格买回],clr:teal,s:9pt)
 } else {
    lab(110pt,38pt,[Sales over the first 31 ticks],s:9pt)
    lab(110pt,57pt,[0.49 × 1 + 0.04 × 30 = 1.69],clr:rust,s:10pt)
    lab(307pt,55pt,[One tick to buy],clr:teal,s:9pt)
 }
}))
