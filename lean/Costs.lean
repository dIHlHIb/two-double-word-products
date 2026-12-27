import Accounting
namespace Budget
open Dyadic
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {N T G R O x a y b h e m j w : Int} {t : Bool}

/-- Downstream cost for small products. Integral cross terms with an
    inexact j force a two-step multiple, by the tie rule. -/
theorem late (s : Scale N T G R O) (v : Pre N T G R x a y b t m)
    (hi : x*y ≤ 2*(R*R)) (le : mag e ≤ G*R) (de : 4*(G*G) ∣ e)
    (hj : rn N m = j) (hw : rn N (e+j)=w) :
    mag (j-m)+mag (w-e-j) ≤ 3*(G*G) ∧
    (G*G ∣ m → mag (j-m)+mag (w-e-j) ≤ 2*(G*G)) := by
  have c := liftScale s
  have z := c.sizes
  have ml := v.smaller hi
  have j3 : mag j ≤ 3*(G*R) := by
    rw [←hj,mag_rn s.n]
    exact rn_le s.n ⟨_,p4 c.pg,dm (dc (by decide : (4:Int) ∣ 8) c.du) 3,
      by rw [scale_mul 4 c.gu]; unfold mag; omega⟩ ml
  have ej : mag (e+j) ≤ 4*(G*R) := by unfold mag at *; omega
  have jb := (bound s.n (p4 c.pg) (scale_mul 4 c.gu) (x:=m) (by omega)).1
  have wb := (bound s.n (p4 c.pg) (scale_mul 4 c.gu) ej).1
  rw [hj] at jb; rw [hw] at wb
  have exact' (dj : 4*(G*G) ∣ j) : w=e+j := by
    have f : Word N (e+j) := ⟨_,p4 c.pg,Int.dvd_add de dj,by rw [scale_mul 4 c.gu]; omega⟩
    exact hw.symm.trans (f.fix s.n)
  have jw := rounded s.n m
  rw [hj] at jw
  by_cases big : 2*(G*R) ≤ mag j
  · have := exact' (jw.grid s.n (p4 c.pg) (by rw [scale_mul 4 c.gu]; omega))
    unfold mag at *; omega
  have lu := low s.n c.pg.twice (scale_mul 2 c.gu) (x:=j) (t:=m-j)
    (by rw [show j+(m-j)=m by omega,hj]) (by omega)
  refine ⟨by unfold mag at *; omega,?_⟩
  intro dm'
  by_cases low' : mag (e+j) ≤ 2*(G*R)
  · have t' := (bound s.n c.pg.twice (scale_mul 2 c.gu) low').1
    rw [hw] at t'; unfold mag at *; omega
  have jd := jw.grid s.n c.pg.twice (by rw [scale_mul 2 c.gu]; unfold mag at *; omega)
  by_cases exactj : j=m
  · unfold mag at *; omega
  have ml' : G*R ≤ mag m := by
    apply Int.le_of_not_gt; intro u
    have f : Word N m := ⟨_,c.pg,dm',by rw [c.gu]; omega⟩
    exact exactj (hj.symm.trans (f.fix s.n))
  have mu' : mag m < 2*(G*R) := by
    apply Int.lt_of_not_ge; intro u
    have f : Word N (2*(G*R)) := ⟨_,c.pg.twice,dm (dc (by decide : (2:Int) ∣ 8) c.du) 2,
      by rw [scale_mul 2 c.gu]; unfold mag; omega⟩
    have := le_rn s.n f u
    rw [←mag_rn s.n,hj] at this; omega
  have cell := in_binade s.n c.pg.twice (x:=m)
    (by rw [scale_mul 2 c.gu]; omega) (by rw [scale_mul 2 c.gu]; omega)
  rw [hj] at cell
  rcases cell.2 with l|⟨_,d⟩
  · have := small (Int.dvd_sub dm' (base jd)) (by unfold mag at *; omega) (by unfold mag at *; omega)
    omega
  · rw [show 2*(2*(G*G))=4*(G*G) by omega] at d
    have := exact' d
    unfold mag at *; omega

def err (N : Int) (t : Bool) (x a y b : Int) :=
  let z := evaluate N t x a y b
  mag ((x+a)*(y+b)-(z.1+z.2))

-- Absolute errors for the three geometric regions, in product ticks.
theorem costs (s : Scale N T G R O) (i : Input N G R x a)
    (k : Input N G R y b) (t : Bool) :
    let E := err N t x a y b
    let D := G*G
    (if t then 2*E ≤ 14*D+T*G else E ≤ 9*D) ∧
    (x=R ∨ y=R → if t then 2*E ≤ 6*D+T*G else E ≤ 4*D) ∧
    (x*y ≤ 2*(R*R) → if t then 2*E ≤ 8*D+T*G else E ≤ 5*D) := by
  dsimp only
  have c := liftScale s
  have z := s.sizes; have sz := c.sizes
  have xl := i.lo; have yl := k.lo; have xu := i.hi; have yu := k.hi
  have xy := Int.mul_le_mul xl yl (by omega) (by omega)
  have up := Int.mul_le_mul (show x ≤ 2*R by omega) (show y ≤ 2*R by omega) (by omega) (by omega)
  rw [Int.mul_assoc,Int.mul_left_comm R 2] at up
  let h := rn N (x*y)
  let e := x*y-h
  let m := mid N t x a y b
  let j := rn N m
  let w := rn N (e+j)
  have he : mag e ≤ 2*(G*R) := by
    have t' := (bound s.n (p4 c.pu) (scale_mul 4 c.uo)
      (x:=x*y) (by unfold mag; omega)).1
    unfold e h; omega
  have dxy : 4*(G*G) ∣ x*y := by
    rw [show 4*(G*G)=2*G*(2*G) by rw [Int.mul_assoc,Int.mul_left_comm G 2]; omega]
    exact mulGrid i.gr k.gr
  have de : 4*(G*G) ∣ e := Int.dvd_sub dxy (round_grid s.n (p4 c.pg) dxy)
  have wr : Word N (R*R) := ⟨_,c.pu,base c.do',by rw [c.uo]; unfold mag; omega⟩
  have lh : R*R ≤ h := le_rn s.n wr xy
  have v : Pre N T G R x a y b t m := before s i k t
  have jb : 2*mag (m-j) ≤ 4*(G*G) ∧ mag j ≤ 4*(G*R) :=
    bound s.n (p4 c.pg) (scale_mul 4 c.gu) v.limit
  have ej : mag (e+j) ≤ 6*(G*R) := by have := bounds e; have := bounds j; unfold mag; omega
  have wb : 2*mag (e+j-w) ≤ 8*(G*G) :=
    (bound s.n (p8 c.pg) (scale_mul 8 c.gu) (x:=e+j) (by omega)).1
  have bw : mag w ≤ 6*(G*R) := by
    unfold w; rw [mag_rn s.n]
    exact rn_le s.n ⟨_,p8 c.pg,dm c.du 6,by rw [scale_mul 8 c.gu]; unfold mag; omega⟩ ej
  have fo := fast_sum s.n (show Word N h from rounded s.n _) (show Word N w from rounded s.n _)
    (by have := bounds h; omega)
  have eq : err N t x a y b ≤ mag (m-x*b-a*y-a*b)+mag (j-m)+mag (w-e-j) := by
    have co : evaluate N t x a y b = fast N h w := by unfold w j m; cases t <;> rfl
    unfold err; dsimp only; rw [co,fo,Int.add_mul,Int.mul_add,Int.mul_add]
    have eh : e=x*y-h := rfl
    unfold mag; omega
  have jb' : mag (j-m) ≤ 2*(G*G) := by unfold mag at *; omega
  have wb' : mag (w-e-j) ≤ 4*(G*G) := by unfold mag at *; omega
  refine ⟨?_,?_,?_⟩
  · split
    next h' => have := v.third h'; omega
    next h' => have := (v.first (by revert h'; cases t <;> decide)).1; omega
  · intro unit
    have ex : Word N (x*y) := by
      rcases unit with l|l
      · have f := rounded s.n (y+b); rw [k.valid] at f
        rw [l,Int.mul_comm]; exact shifted s.pu f
      · have f := rounded s.n (x+a); rw [i.valid] at f
        rw [l]; exact shifted s.pu f
    have ez : e=0 := by unfold e h; rw [ex.fix s.n,Int.sub_self]
    have wz : w=e+j := by unfold w; rw [ez,Int.zero_add]; exact (rounded s.n m).fix s.n
    rw [wz,show e+j-e-j=0 by omega,show mag 0=0 by rfl] at eq
    split
    next h' => have := v.third h'; omega
    next h' => have := (v.first (by revert h'; cases t <;> decide)).2.1 unit; omega
  · intro hi
    have l : mag e ≤ G*R := by
      have t' := (bound s.n c.pu.twice (scale_mul 2 c.uo) (x:=x*y) (by unfold mag; omega)).1
      unfold e h; omega
    have r := late s v hi l de (j:=j) (w:=w) rfl rfl
    split
    next h' => have := v.third h'; omega
    next h' =>
      have f := v.first (by revert h'; cases t <;> decide)
      rcases f.2.2 with f'|f'
      · omega
      · have := r.2 f'; omega
#print axioms costs
end Budget
