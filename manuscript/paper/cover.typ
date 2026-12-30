#import "layout.typ": *
// The intersection of the integer partition with [-24080,24080] x [0,24080].
#let leaves = (
  (-24080, -18061, 0, 6020, 3),
  (-24080, -18061, 6020, 12040, 3),
  (-18061, -15051, 0, 6020, 3),
  (-15051, -12041, 0, 3010, 3),
  (-15051, -13546, 3010, 6020, 3),
  (-13546, -12041, 3010, 4515, 3),
  (-13546, -12041, 4515, 6020, 3),
  (-18061, -12041, 6020, 12040, 3),
  (-24080, -12041, 12040, 24080, 3),
  (-12041, -9031, 0, 3010, 3),
  (-12041, -11289, 3010, 4515, 3),
  (-11289, -10536, 3010, 4515, 3),
  (-12041, -10536, 4515, 6020, 3),
  (-10536, -9031, 3010, 6020, 3),
  (-9031, -6021, 0, 6020, 3),
  (-12041, -9031, 6020, 12040, 3),
  (-9031, -6021, 6020, 9030, 3),
  (-9031, -6021, 9030, 12040, 3),
  (-6021, -3011, 0, 6020, 3),
  (-3011, -2259, 0, 1505, 3),
  (-2259, -1506, 0, 1505, 0),
  (-3011, -1506, 1505, 3010, 3),
  (-1506, 0, 0, 1505, 0),
  (-1506, -753, 1505, 3010, 3),
  (-753, 0, 1505, 2257, 0),
  (-753, 0, 2257, 3010, 3),
  (-3011, 0, 3010, 6020, 3),
  (-6021, -3011, 6020, 9030, 3),
  (-6021, -3011, 9030, 12040, 3),
  (-3011, 0, 6020, 9030, 3),
  (-3011, -1506, 9030, 10535, 3),
  (-3011, -1506, 10535, 12040, 3),
  (-1506, 0, 9030, 12040, 3),
  (-12041, 0, 12040, 24080, 3),
  (0, 1505, 0, 1505, 0),
  (0, 1505, 1505, 3010, 1),
  (1505, 3010, 0, 3010, 1),
  (0, 3010, 3010, 6020, 1),
  (3010, 6020, 0, 6020, 1),
  (0, 3010, 6020, 9030, 1),
  (0, 3010, 9030, 12040, 3),
  (3010, 6020, 6020, 12040, 3),
  (6020, 12040, 0, 12040, 3),
  (0, 12040, 12040, 24080, 3),
  (12040, 24080, 0, 24080, 3))
#let disks(zh:false) = {
  let amber = rgb("#db7536")
  let mapcolors=(rgb("#8ea7c2"),rgb("#78bbb1"),amber,rgb("#edf3f6"))
  let k=110pt/24080
  let u=54pt/calc.sqrt(53088477)
  let x0=101pt
  let y0=55pt
  let xa=x0+u*(1505 - 5469)
  let xb=x0+u*(3010 - 5469)
  let ya=y0 - u*(3010 - 5469)
  let yb=y0 - u*(0 - 5469)
  let dot(x,y,r,c) = place(std.top+left,dx:x - r,dy:y - r,circle(radius:r,fill:c))
  let label(x,y,m) = place(std.top+left,dx:x,dy:y,text(font:cjk,size:8.5pt,fill:steel,m))
  set par(justify:false,leading:4pt)
  block(width:100%,height:146pt,above:9pt,below:6pt)[
    #grid(columns:(1fr,1fr),gutter:12pt,
      align(center)[
        #lab(if zh {[原点附近的 45 块]}else{[45 local pieces of the tree]})
        #v(7pt)
        #block(width:220pt,height:110pt)[
          #for (l,r,b,t,c) in leaves {
            place(std.top+left,dx:k*(24080+l),dy:k*(24080 - t),rect(width:k*(r - l),height:k*(t - b),fill:mapcolors.at(c),stroke:.45pt+rgb("#7a95a5")))
          }
          #place(std.top+left,dx:k*(24080+1505),dy:k*(24080 - 3010),rect(width:k*1505,height:k*3010,fill:amber,stroke:.8pt+rust))
          #dot(110pt,110pt,2.3pt,dark)
          #label(118pt,113pt,if zh {[原点]} else {[origin]})
        ]
      ],
      align(center)[
        #lab(if zh {[放大橙色矩形，检查四角]}else{[The orange leaf and its disk]})
        #v(7pt)
        #block(width:210pt,height:110pt)[
          #place(std.top+left,dx:x0 - 54pt,dy:y0 - 54pt,circle(radius:54pt,fill:wash,stroke:.92pt+teal))
          #place(std.top+left,dx:xa,dy:ya,rect(width:xb - xa,height:yb - ya,fill:amber,stroke:.45pt+rust))
          #for x in (xa,xb) { for y in (ya,yb){ dot(x,y,1.75pt,rust) } }
          #dot(x0,y0,2.2pt,dark)
          #label(x0+5pt,y0+2pt,if zh {[圆心]}else{[$a$]})
          #label(1pt,yb - 6pt,if zh {[余量最小]}else{[least slack]})
          #place(std.top+left,dx:44pt,dy:yb,line(length:xa - 47pt,stroke:.5pt+rust))
        ]
      ]
    )
  ]
}
