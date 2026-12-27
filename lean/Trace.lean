import Price
namespace Budget
open Dyadic
set_option maxHeartbeats 700000
variable {N T G R O x a y b e m j w : Int} {t : Bool}

structure Trace (N G R x a y b e m j w : Int) (t : Bool) : Prop where
  residual : e=x*y-rn N (x*y)
  eb : mag e ≤ G*R
  de : 4*(G*G) ∣ e
  midEq : m = mid N t x a y b
  stepJ : j = rn N m
  stepW : w = rn N (e+j)
  jb : mag (j-m) ≤ 2*(G*G)
  wb : mag (w-e-j) ≤ 2*(G*G)
  large : 2*(G*R) ≤ mag j → w=e+j
  smallJ : mag j < 2*(G*R) → mag (j-m) ≤ G*G
  smallW : mag (e+j) ≤ 2*(G*R) → mag (w-e-j) ≤ G*G
  bill : mag (j-m)+mag (w-e-j) ≤ 3*(G*G)
  integral : G*G ∣ m → mag (j-m)+mag (w-e-j) ≤ 2*(G*G)
  exactErr : err N t x a y b = mag (x*b+a*y+a*b+e-w)

theorem traceRun (s : Scale N T G R O) (i : Input N G R x a)
    (k : Input N G R y b) (t : Bool) (hi : x*y ≤ 2*(R*R)) :
    ∃ e m j w, Trace N G R x a y b e m j w t := by
  let c := liftScale s
  have z := c.sizes
  let h := rn N (x*y)
  let e := x*y-h
  let m := mid N t x a y b
  let j := rn N m
  let w := rn N (e+j)
  have xy := Int.mul_le_mul i.lo k.lo (Int.le_of_lt s.pu.pos)
    (Int.le_trans (Int.le_of_lt s.pu.pos) i.lo)
  have eb : mag e ≤ G*R := by
    have := (bound s.n c.pu.twice (scale_mul 2 c.uo) (x:=x*y) (by unfold mag; omega)).1
    unfold e h; omega
  have de : 4*(G*G) ∣ e := by
    have d : 4*(G*G) ∣ x*y := by
      rw [show 4*(G*G)=2*G*(2*G) by rw [Int.mul_assoc,Int.mul_left_comm G 2]; omega]
      exact mulGrid i.gr k.gr
    exact Int.dvd_sub d (round_grid s.n (p4 c.pg) d)
  have v := before s i k t
  have ml : mag m ≤ 3*(G*R) := v.smaller hi
  have jl : mag j ≤ 3*(G*R) := by
    unfold j; rw [mag_rn s.n]
    exact rn_le s.n ⟨_,p4 c.pg,dm (dc (by decide : (4:Int) ∣ 8) c.du) 3,
      by rw [scale_mul 4 c.gu]; unfold mag; omega⟩ ml
  have ej : mag (e+j) ≤ 4*(G*R) := by unfold mag at *; omega
  have jb : 2*mag (m-j) ≤ 4*(G*G) :=
    (bound s.n (p4 c.pg) (scale_mul 4 c.gu) (x:=m) (by omega)).1
  have wb : 2*mag (e+j-w) ≤ 4*(G*G) :=
    (bound s.n (p4 c.pg) (scale_mul 4 c.gu) ej).1
  have r := late s v hi eb de (j:=j) (w:=w) rfl rfl
  refine ⟨e,m,j,w,rfl,eb,de,rfl,rfl,rfl,by unfold mag at *; omega,
    by unfold mag at *; omega,?_,?_,?_,r.1,r.2,?_⟩
  · intro big
    have dj := (show Word N j from rounded s.n m).grid s.n (p4 c.pg) (by rw [scale_mul 4 c.gu]; omega)
    exact Word.fix ⟨_,p4 c.pg,Int.dvd_add de dj,by rw [scale_mul 4 c.gu]; omega⟩ s.n
  · intro sm
    have := low s.n c.pg.twice (scale_mul 2 c.gu) (x:=j) (t:=m-j)
      (by rw [show j+(m-j)=m by omega]) sm
    unfold mag at *; omega
  · intro sm
    have u : 2*mag (e+j-w) ≤ 2*(G*G) := (bound s.n c.pg.twice (scale_mul 2 c.gu) sm).1
    unfold mag at *; omega
  have wr : Word N (R*R) := ⟨_,c.pu,base c.do',by rw [c.uo]; unfold mag; omega⟩
  have lh : R*R ≤ h := le_rn s.n wr xy
  have bw : mag w ≤ 4*(G*R) := (bound s.n (p4 c.pg) (scale_mul 4 c.gu) ej).2
  have fo := fast_sum s.n (show Word N h from rounded s.n _) (show Word N w from rounded s.n _)
    (by have := bounds h; omega)
  have co : evaluate N t x a y b = fast N h w := by unfold w j m; cases t <;> rfl
  unfold err; dsimp only; rw [co,fo,Int.add_mul,Int.mul_add,Int.mul_add]
  congr 1; unfold e; omega

-- The distance to a grid point is almost a full error unit.
-- The exact value lies below an integral multiple z by d.
theorem direction {D z d q : Int} (_pos : 0 < D) (u : D ∣ z) (v : D ∣ q)
    (err : mag (q-(z-d)) ≤ D) (big : 3*D < 4*mag (q-(z-d)))
    (pert : 0 < d ∧ 4*d ≤ 3*D) : q = z-D := by
  have h := Int.dvd_sub u v
  have lt : 0 < z-q := by
    by_cases l : z < q
    · have := Int.le_of_dvd (show 0 < q-z by omega) (Int.dvd_sub v u)
      unfold mag at *; omega
    unfold mag at *; omega
  have := Int.le_of_dvd lt h
  by_cases eq : z-q=D
  · omega
  have := Int.le_of_dvd (show 0 < z-q-D by omega) (Int.dvd_sub h (Int.dvd_refl _))
  unfold mag at *; omega

theorem coarseGrid (s : Scale N T G R O) (i : Input N G R x a)
    {d : Int} (h : T ∣ d) : G*G ∣ x*G-R*d := by
  apply Int.dvd_sub (factor (base i.gr))
  rw [←show R*T = G*G by rw [←s.gu,Int.mul_right_comm,s.tg]]
  exact mulGrid (Int.dvd_refl _) h

theorem nearest {u q : Int} (s : Scale N T G R O)
    (eq : rn N u = q) (big : 3*(G*G) < 4*mag (q-u)) :
    G*R < mag u ∧ G*R ≤ mag q ∧ 2*(G*G) ∣ q := by
  have c := liftScale s
  have f : G*R < mag u := by
    apply Int.lt_of_not_ge; intro h
    have := (bound s.n c.pg c.gu h).1
    rw [eq] at this; unfold mag at *; omega
  have g : G*R ≤ mag q := by
    apply Int.le_of_not_gt; intro h
    have := low s.n c.pg c.gu (x:=q) (t:=u-q)
      (by rw [show q+(u-q)=u by omega,eq]) h
    unfold mag at *; omega
  exact ⟨f,g,(show Word N q by rw [←eq]; exact rounded s.n _).grid s.n c.pg.twice
    (by rw [scale_mul 2 c.gu]; omega)⟩
#print axioms traceRun
#print axioms direction
end Budget
