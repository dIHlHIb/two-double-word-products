import Fused
namespace Budget
open Dyadic
set_option maxHeartbeats 800000
variable {N T G R O x a y b e m j w q v : Int}

theorem directions (s : Scale N T G R O) (z : Size T G R)
    (i : Input N G R x a) (k : Input N G R y b)
    (h : Hot T G R x a y b q j v) :
    q = x*G-R*(G-b) ∧ j = q+y*G-R*(G-a)-G*G := by
  obtain ⟨⟨xl,yl,xy⟩,⟨al,au,bl,bu⟩,⟨ql,dq,qe,qh⟩,⟨_,ju,dj,je,jh⟩,⟨_,ve⟩⟩ := h
  obtain ⟨tp,g,r,rt,tt,gt,gg,rg,_⟩ := z
  have da := i.fmt.grid s.n s.pt (by rw [s.tg];unfold mag;omega)
  have db := k.fmt.grid s.n s.pt (by rw [s.tg];unfold mag;omega)
  have lt : a < G := by
    by_cases eq : a=G
    · subst a
      have l := Int.mul_le_mul_of_nonneg_left yl (by omega : 0 ≤ G)
      rw [Int.mul_add,Int.mul_left_comm G 2] at l
      unfold mag at je;omega
    omega
  have la := advance da (base s.dg) lt
  have u := Int.mul_le_mul (show a ≤ G-T by omega) bu (by omega) (by omega)
  rw [Int.sub_mul,Int.mul_comm T G] at u
  have l := Int.mul_le_mul al bl (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm G 7,
    Int.mul_left_comm T 7,Int.mul_comm T G] at l
  have dx := Int.mul_le_mul (show x-R ≤ 6*G by omega) (show G-b ≤ 7*T by omega)
    (by omega) (by omega)
  have dy := Int.mul_le_mul (show y-R ≤ 6*G by omega) (show G-a ≤ 31*T by omega)
    (by omega) (by omega)
  rw [Int.mul_assoc,Int.mul_left_comm G 7] at dx
  rw [Int.mul_assoc,Int.mul_left_comm G 31] at dy
  have px := Int.mul_nonneg (show 0 ≤ x-R by omega) (show 0 ≤ G-b by omega)
  have py := Int.mul_pos (show 0 < y-R by omega) (show 0 < G-a by omega)
  constructor
  · have id : x*G-R*(G-b)+G*G-(G*G-v+(x-R)*(G-b)) = x*b+v := by
      rw [Int.sub_mul x R,Int.mul_sub x]; omega
    have f := direction (by omega : 0 < G*G)
      (Int.dvd_add (coarseGrid s i (Int.dvd_sub (base s.dg) db)) (Int.dvd_refl _))
      (base dq) (d := G*G-v+(x-R)*(G-b)) (by rw [id]; exact qe)
      (by rw [id];exact qh) (by unfold mag at ve;omega)
    omega
  have id : q+(y*G-R*(G-a))-(y-R)*(G-a) = a*y+q := by
    rw [Int.sub_mul y R,Int.mul_sub y,Int.mul_comm a y]; omega
  have f := direction (by omega : 0 < G*G)
    (Int.dvd_add (base dq) (coarseGrid s k (Int.dvd_sub (base s.dg) da))) (base dj)
    (d := (y-R)*(G-a)) (by rw [id];exact je) (by rw [id];exact jh) ⟨py,by omega⟩
  omega

theorem deficits (s : Scale N T G R O) (z : Size T G R)
    (i : Input N G R x a) (k : Input N G R y b)
    (h : Hot T G R x a y b q j v) :
    5*T ≤ (G-a)+(G-b) ∧
    (x+y ≥ 2*R+6*G → 7*T ≤ (G-a)+(G-b)) := by
  obtain ⟨qe,je⟩ := directions s z i k h
  have xl := h.bounds.1; have yl := h.bounds.2.1
  have r := z.rt; have p := s.pg.pos
  have jm := advance h.next.2.2.1 (dm (dc (by decide : (2:Int) ∣ 8) (liftScale s).du) 2) h.next.2.1
  constructor
  · have := Int.mul_le_mul_of_nonneg_right (show 2*R+4*G ≤ x+y by omega) (Int.le_of_lt p)
    rw [Int.add_mul,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 4,Int.mul_comm R G] at this
    apply Int.le_of_mul_le_mul_left _ s.pu.pos
    rw [Int.mul_left_comm,Int.mul_add,r];omega
  · intro high
    have := Int.mul_le_mul_of_nonneg_right high (Int.le_of_lt p)
    rw [Int.add_mul,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 6,Int.mul_comm R G] at this
    apply Int.le_of_mul_le_mul_left _ s.pu.pos
    rw [Int.mul_left_comm,Int.mul_add,r];omega


theorem highCost (s : Scale N T G R O) (z : Size T G R)
    (i : Input N G R x a) (k : Input N G R y b)
    (h : Hot T G R x a y b q j v) (r : Trace N G R x a y b e m j w true)
    (high : x+y ≥ 2*R+6*G) : err N true x a y b ≤ refE true G T := by
  have lo := (deficits s z i k h).2 high
  obtain ⟨qe,je⟩ := directions s z i k h
  obtain ⟨⟨xl,yl,xy⟩,⟨al,au,bl,bu⟩,_⟩ := h
  obtain ⟨tp,g,_,_,tt,gt,gg,_,_⟩ := z
  have l := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt s.pg.pos)
  rw [Int.mul_add,Int.mul_left_comm] at l
  have dx := Int.mul_le_mul_of_nonneg_right (show 2*G ≤ x-R by omega) (show 0 ≤ G-b by omega)
  have dy := Int.mul_le_mul_of_nonneg_right (show 2*G ≤ y-R by omega) (show 0 ≤ G-a by omega)
  rw [Int.mul_assoc] at dx dy
  have ux := Int.mul_le_mul (show x-R ≤ 6*G by omega) (show G-b ≤ 7*T by omega)
    (by omega) (by omega)
  have uy := Int.mul_le_mul (show y-R ≤ 6*G by omega) (show G-a ≤ 31*T by omega)
    (by omega) (by omega)
  rw [Int.mul_assoc,Int.mul_left_comm G 7] at ux
  rw [Int.mul_assoc,Int.mul_left_comm G 31] at uy
  have ab := Int.mul_le_mul au bu (by omega) (by omega)
  have save := Int.mul_le_mul (show G-a ≤ 31*T by omega) (show G-b ≤ 7*T by omega)
    (by omega) (by omega)
  rw [Int.mul_assoc 31,Int.mul_left_comm T 7,Int.sub_mul,Int.mul_sub a,Int.mul_comm a G] at save
  rw [Int.mul_sub G G a,Int.mul_sub G G b] at l
  rw [Int.mul_sub G] at save
  rw [Int.mul_sub G] at dx dy
  have fa : x*b = q-(x-R)*(G-b) := by rw [qe,Int.sub_mul x R,Int.mul_sub x];omega
  have fb : a*y = j-q+G*G-(y-R)*(G-a) := by rw [je,Int.sub_mul y R,Int.mul_sub y,Int.mul_comm a y];omega
  have pl := Int.mul_pos (show 0 < a by omega) (show 0 < b by omega)
  have wb := r.wb
  rw [r.exactErr,fa,fb]
  simp only [refE,↓reduceIte]
  unfold mag at wb ⊢;omega

theorem thirdOnly (s : Scale N T G R O) (n : 256 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b) (hit : Hit N T G R true x a y b) :
    x=R+2*G ∧ y=R+2*G ∧ a=G-3*T ∧ b=G-2*T ∧
    err N true x a y b ≤ refE true G T := by
  have z := size s n
  obtain ⟨e,m,j,w,r⟩ := traceRun s i k true (localize s n i k hit).1
  let v := rn N (a*b)
  let q := rn N (x*b+v)
  have h := hot s n i k hit r (v:=v) (q:=q) rfl rfl
  obtain ⟨qe,je⟩ := directions s z i k h
  have dc' := (deficits s z i k h).1
  obtain ⟨xl,yl,us⟩ := h.bounds
  obtain ⟨al,au,bl,bu⟩ := h.lows
  have tp := z.tp; have g := z.g; have sizeR := z.r
  have limit : x+y < 2*R+6*G := by
    apply Int.lt_of_not_ge; intro u
    have pay := paid z hit (highCost s z i k h r u)
    have l := productCut z (by omega) (by omega) pay
    change x+a+(y+b) < 2*R+7*G at l
    omega
  have sx : x=R+2*G := by
    have := fun h => advance (highDvd s 1) i.gr h
    omega
  have sy : y=R+2*G := by
    have := fun h => advance (highDvd s 1) k.gr h
    omega
  have rt := z.rt; have rg := z.rg; have gg := z.gg; have gt := z.gt; have tt := z.tt
  have ql := h.cross.1
  have qb : q=G*R := by
    have low := Int.mul_nonneg (Int.le_of_lt s.pu.pos) (show 0 ≤ G-b by omega)
    rw [sx,Int.add_mul,Int.mul_assoc 2,Int.mul_comm R G] at qe
    have neq : b ≠ G := by
      intro eq
      have word := k.valid
      rw [eq,sy] at word
      have tie := bin s.n s.pg.twice (scale_mul 2 s.gu)
        (x:=R+2*G+G) (y:=R+4*G) (by omega) (by omega)
        (Int.dvd_add (dc (by decide : (2:Int) ∣ 8) s.du) (mult (by decide : (2:Int) ∣ 4) G))
        (.inr ⟨by omega,by omega,by
          rw [show 2*(2*G)=4*G by omega]
          exact Int.dvd_add (dc (by decide : (4:Int) ∣ 8) s.du) (Int.dvd_refl _)⟩)
      omega
    have pos := Int.mul_pos s.pu.pos (show 0 < G-b by omega)
    have := fun u => advance (dc (by decide : (2:Int) ∣ 8) (liftScale s).du) h.cross.2.1 u
    omega
  have be : b=G-2*T := by
    rw [sx,Int.add_mul,Int.mul_assoc 2,Int.mul_comm R G] at qe
    have : G-b = 2*T := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt s.pu.pos)
      (by rw [Int.mul_left_comm R 2,rt];omega : R*(G-b)=R*(2*T))
    omega
  have jj : j=2*(G*R)-2*(G*G) := by
    have jl := h.next.1
    rw [sx,sy,show R+2*G-R=2*G by omega,Int.mul_assoc,Int.mul_left_comm G 2] at jl
    have d := h.next.2.2.1
    have lo := advance d (dm (dc (by decide : (2:Int) ∣ 8) (liftScale s).du) 2) h.next.2.1
    have := advance d (Int.dvd_sub (dm (dc (by decide : (2:Int) ∣ 8) (liftScale s).du) 2)
      (Int.dvd_refl _))
    omega
  have ae : a=G-3*T := by
    rw [sy,Int.add_mul,Int.mul_assoc 2,Int.mul_comm R G] at je
    have : G-a = 3*T := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt s.pu.pos)
      (by rw [Int.mul_left_comm R 3,rt];omega : R*(G-a)=R*(3*T))
    omega
  refine ⟨sx,sy,ae,be,?_⟩
  have wb := r.wb
  rw [r.exactErr,sx,sy,ae,be]
  simp only [refE,↓reduceIte,Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm R 2,Int.mul_left_comm R 3,Int.mul_left_comm G 2,Int.mul_left_comm G 3,
    Int.mul_left_comm T 2,Int.mul_left_comm T 3,Int.mul_comm T G,Int.mul_comm T R,
    Int.mul_comm R G,rt]
  unfold mag at wb ⊢;omega
#print axioms directions
#print axioms thirdOnly
end Budget
