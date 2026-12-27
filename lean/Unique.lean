import FirstMax
namespace Budget
open Dyadic
set_option maxHeartbeats 1000000
variable {N T G R O x a y b e m j w q v : Int} {t : Bool}

theorem paid (z : Size T G R) (hit : Hit N T G R t x a y b)
    (cost : err N t x a y b ≤ refE t G T) :
    (x+a)*(y+b) ≤ refP t R G T := by
  obtain ⟨pos,p,_⟩ := compareRef z t
  apply Int.le_of_mul_le_mul_left _ p
  rw [Int.mul_comm (refE ..) (refP ..)]
  exact Int.le_trans hit (Int.mul_le_mul_of_nonneg_left cost (Int.le_of_lt pos))

theorem productCut (z : Size T G R)
    (hx : R ≤ x+a) (hy : R ≤ y+b) (u : (x+a)*(y+b) ≤ refP t R G T) :
    x+a+(y+b) < 2*R + (if t then 7 else 9)*G := by
  obtain ⟨tp,g,r,rt,tt,gt,gg,rg,rr⟩ := z
  have d := Int.mul_nonneg (show 0 ≤ x+a-R by omega) (show 0 ≤ y+b-R by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (x+a) R] at d
  apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ R by omega)
  rw [Int.mul_add R (x+a),Int.mul_add R (2*R),Int.mul_left_comm R 2,Int.mul_left_comm R _ G,Int.mul_comm R G]
  cases t <;> simp only [refP,Bool.false_eq_true,↓reduceIte,Int.add_mul,
    Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm R 3,
    Int.mul_left_comm G 3,Int.mul_left_comm T 3,Int.mul_left_comm R 2,
    Int.mul_left_comm G 2,Int.mul_left_comm T 2,Int.mul_left_comm R 5,
    Int.mul_left_comm G 5,Int.mul_left_comm T 5,Int.mul_comm T R,Int.mul_comm R G,
    Int.mul_comm T G,rt] at u d ⊢ <;> omega

-- Round a lower/upper comparison out to the next grid point.
theorem advance {d f g : Int} (h : d ∣ f) (k : d ∣ g) (u : f < g) : f+d ≤ g := by
  have := Int.le_of_dvd (show 0 < g-f by omega) (Int.dvd_sub k h); omega

theorem highDvd (s : Scale N T G R O) (k : Int) : 2*G ∣ R+k*(2*G) :=
  Int.dvd_add (dc (by decide : (2:Int) ∣ 8) s.du) (times ..)

theorem firstOnly (s : Scale N T G R O) (n : 256 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b)
    (hit : Hit N T G R false x a y b) :
    a=G-T ∧ b=G-T ∧ ((x=R+2*G ∧ y=R+4*G) ∨ (x=R+4*G ∧ y=R+2*G)) ∧
    err N false x a y b ≤ refE false G T := by
  have z := size s n
  obtain ⟨hi,xl,yl,sum,_,large⟩ := localize s n i k hit
  obtain ⟨e,m,j,w,r⟩ := traceRun s i k false hi
  let q := rn N (x*b)
  let v := rn N (a*y)
  have eq : m=q+v := r.midEq
  obtain ⟨bq,bv,bill,ml⟩ := heavy s z i k r large (q:=q) (v:=v) rfl rfl
  obtain ⟨bl,bu,qm,qe,qdir,qs⟩ := down (q:=q) s z i k xl (by omega) rfl bq
  rw [Int.mul_comm a y] at bv
  obtain ⟨al,au,vm,ve,vdir,vs⟩ := down s z k i yl (by omega) (q:=v) (by rw [Int.mul_comm]) bv
  have tp := z.tp; have g := z.g; have rg := z.rg; have gg := z.gg; have gt := z.gt
  have tt := z.tt; have rt := z.rt; have rr := z.r
  have gp := Int.le_of_lt s.pg.pos
  have step := Int.dvd_add (nearest s (q:=q) (u:=x*b) rfl bq).2.2
    (nearest s (q:=v) (u:=y*a) (by rw [Int.mul_comm]) bv).2.2
  have dv : 2*(G*G) ∣ mag m := absD (eq.symm ▸ step)
  have mm := advance (dm (dc (by decide : (2:Int) ∣ 8) (liftScale s).du) 2) dv ml
  have dh := Int.dvd_add i.gr k.gr
  have low : 2*R+6*G ≤ x+y := by
    have ta := Int.mul_le_mul_of_nonneg_left al (Int.le_of_lt s.pu.pos)
    have tb := Int.mul_le_mul_of_nonneg_left bl (Int.le_of_lt s.pu.pos)
    rw [rt] at ta tb
    have h : mag m ≤ mag q + mag v := by unfold mag; omega
    apply Int.le_of_mul_le_mul_right _ s.pg.pos
    rw [Int.add_mul,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 6,Int.mul_comm R G]; omega
  have xx := Int.mul_le_mul_of_nonneg_right xl (Int.le_of_lt s.pt.pos)
  have yy := Int.mul_le_mul_of_nonneg_right yl (Int.le_of_lt s.pt.pos)
  rw [Int.add_mul,Int.mul_assoc 2,rt] at xx yy
  rw [Int.sub_mul,rt] at qe ve
  have pos : 0 < a ∧ 0 < b := by
    have u := Int.mul_le_mul_of_nonneg_right i.hi gp
    have l := Int.mul_le_mul_of_nonneg_right k.hi gp
    rw [Int.sub_mul,Int.mul_assoc 2,Int.mul_assoc 2 G,Int.mul_comm R G] at u l
    have qx : mag q ≤ x*G := (cross s i k).2.1
    have vy : mag v ≤ y*G := by unfold v; rw [Int.mul_comm a y]; exact (cross s k i).2.1
    have ce := (cross s i k).2.2.1
    change mag (q-x*b) ≤ _ at ce
    have cf := (cross s k i).2.2.1
    rw [Int.mul_comm y a] at cf
    change mag (v-a*y) ≤ _ at cf
    have hn : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by unfold mag at *; omega
    rcases hn with h|h
    · exact h
    have ap := Int.mul_pos_of_neg_of_neg h.1 h.2
    have ab : mag (a*b) ≤ G*G := by
      rw [absProd]; exact Int.mul_le_mul i.low k.low (bounds b).1 gp
    rw [show mag a = -a by unfold mag;omega,Int.mul_neg,Int.mul_comm y a] at ve vdir
    rw [show mag b = -b by unfold mag;omega,Int.mul_neg] at qe qdir
    change 24*(G*G) < 5*err N false x a y b at large
    rw [r.exactErr] at large
    unfold mag at *; omega
  rw [show mag a=a by unfold mag;omega] at al au ve vm vdir
  rw [show mag b=b by unfold mag;omega] at bl bu qe qm qdir
  have qpos : 0 < q := by omega
  have vpos : 0 < v := by omega
  rw [show mag v=v by unfold mag;omega,Int.mul_comm y a] at ve vdir
  rw [show mag q=q by unfold mag;omega] at qe qdir
  have prod : a*b ≤ (G-T)*(G-T) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm T G] at prod
  have ct := Int.mul_le_mul_of_nonneg_right low (Int.le_of_lt s.pt.pos)
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 6,rt] at ct
  have cost : err N false x a y b ≤ refE false G T := by
    have cf := (cross s k i).2.2.1
    rw [Int.mul_comm y a] at cf
    change mag (v-a*y) ≤ _ at cf
    have ce : mag (q-x*b) ≤ G*G := (cross s i k).2.2.1
    have := Int.mul_pos pos.1 pos.2
    rw [r.exactErr]
    simp only [refE,Bool.false_eq_true,↓reduceIte]
    unfold mag at *; omega
  have p := productCut z (by omega) (by omega) (paid z hit cost)
  change x+a+(y+b) < 2*R+9*G at p
  have up : x+y ≤ 2*R+6*G := by
    apply Int.le_of_not_gt; intro h
    have f := advance (Int.dvd_add (highDvd s 1) (highDvd s 2)) dh (by omega)
    omega
  have fx := fun h => advance (highDvd s 1) i.gr h
  have fy := fun h => advance (highDvd s 1) k.gr h
  have l := Int.mul_le_mul_of_nonneg_right up gp
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 6,Int.mul_comm R G] at l
  have ta := Int.mul_le_mul_of_nonneg_left al (Int.le_of_lt s.pu.pos)
  have tb := Int.mul_le_mul_of_nonneg_left bl (Int.le_of_lt s.pu.pos)
  have h : mag m ≤ mag q + mag v := by unfold mag; omega
  have ea : G-a=T := Int.eq_of_mul_eq_mul_left (by omega : R ≠ 0) (by omega : R*(G-a)=R*T)
  have eb : G-b=T := Int.eq_of_mul_eq_mul_left (by omega : R ≠ 0) (by omega : R*(G-b)=R*T)
  exact ⟨by omega,by omega,by omega,cost⟩
#print axioms firstOnly
end Budget
