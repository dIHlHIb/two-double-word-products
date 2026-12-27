import Local
namespace Budget.Earlier
open Dyadic
set_option maxHeartbeats 700000
set_option linter.unusedVariables false
variable {N T G R O x a y b h e q v m j w : Int} {t : Bool}

structure Stage (N T G R x a y b : Int) (t : Bool) (e m j w : Int) : Prop where
  residual : e=x*y-rn N (x*y)
  args : m=mid N t x a y b
  jr : rn N m=j
  wr : rn N (e+j)=w
  errEq : err N t x a y b = mag (x*b+a*y+a*b+e-w)
  de : 4*(G*G) ∣ e
  eb : mag e ≤ G*R
  jl : mag j ≤ 3*(G*R)
  jb : mag (j-m) ≤ 2*(G*G)
  wb : mag (w-e-j) ≤ 2*(G*G)
  exactW : 2*(G*R) ≤ mag j → w=e+j
  both : mag (j-m)+mag (w-e-j) ≤ 3*(G*G)
  integral : G*G ∣ m → mag (j-m)+mag (w-e-j) ≤ 2*(G*G)

theorem stage (s : Scale N T G R O) (i : Input N G R x a) (k : Input N G R y b)
    (u : Close t N T G R x a y b) : ∃ e m j w, Stage N T G R x a y b t e m j w := by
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
  have le : mag e ≤ G*R := by
    have := u.sm
    have re := (bound s.n c.pu.twice (scale_mul 2 c.uo)
      (x:=x*y) (by unfold mag;omega)).1
    unfold e h;omega
  have sj : mag j ≤ 3*(G*R) := by
    unfold j
    rw [mag_rn s.n]
    exact rn_le s.n ⟨_,p4 c.pg,dm (dc (by decide : (4:Int) ∣ 8) c.du) 3,
      by rw [scale_mul 4 c.gu]; unfold mag;omega⟩ (v.smaller u.sm)
  have lt := late s v u.sm le de (j:=j) (w:=w) rfl rfl
  refine ⟨e,m,j,w,rfl,rfl,rfl,rfl,?_,de,le,sj,?_,?_,?_,lt.1,lt.2⟩
  · have co : evaluate N t x a y b = fast N h w := by unfold w j m;cases t <;> rfl
    unfold err;dsimp only;rw [co,fo,Int.add_mul,Int.mul_add,Int.mul_add]
    have : e=x*y-h := rfl
    congr 1;omega
  · unfold mag at *;omega
  · have := (bound s.n (p4 c.pg) (scale_mul 4 c.gu)
      (x:=e+j) (by unfold mag at *;omega)).1
    change 2*mag (e+j-w) ≤ _ at this
    unfold mag at *;omega
  · intro hj
    have dj := (show Word N j from rounded s.n _).grid s.n (p4 c.pg)
      (by rw [scale_mul 4 c.gu];omega)
    exact (show Word N (e+j) from ⟨_,p4 c.pg,Int.dvd_add de dj,
      by rw [scale_mul 4 c.gu];unfold mag at *;omega⟩).fix s.n
end Budget.Earlier
