import Exact
namespace Products
open Budget Dyadic
variable {p : Nat} {x a y b u v : Int}

theorem magnitudes (u v : Int) : mag (u*v) = mag u * mag v := by
  unfold mag;rw [Int.natAbs_mul,Int.natCast_mul]

theorem commute (hp : 3≤p) (u : Int) (h : Pow (mag u)) (x : Int) :
    Binary.rn p (x*u) = Binary.rn p x*u := by
  obtain ⟨k,hk⟩ := h
  have e : mag u = (2:Int)^k := hk.trans (powN k).symm
  have r := Binary.rn_scale (p:=p) (by omega) x k
  have d := bounds u
  rcases (show u=(2:Int)^k ∨ u= -((2:Int)^k) by omega) with eq|eq
  · rw [eq];exact r
  rw [eq,Int.mul_neg,Int.mul_neg,Budget.same p hp,Dyadic.rn_neg (scales p 0 hp).n,
    ←Budget.same p hp,r]

theorem rescale (hp : 3≤p) (t : Bool) (x a y b : Int) (hu : Pow (mag u)) (hv : Pow (mag v)) :
    loss p t (x*u) (a*u) (y*v) (b*v) = loss p t x a y b*(u*v) := by
  have m (c d : Int) : c*u*(d*v) = c*d*(u*v) := by ac_rfl
  have h : Pow (mag (u*v)) := by rw [magnitudes];exact hu.mul hv
  cases t <;> simp only [loss,product,fast,Bool.false_eq_true,↓reduceIte,←Int.add_mul,
    ←Int.sub_mul,m,commute hp (u*v) h]

def expo (x : Int) := x.natAbs.log2
def unit (p : Nat) (x y : Int) :=
  if x<0 then -(N p*(N p*N (expo y))) else N p*(N p*N (expo y))

theorem unitPow (p : Nat) (x y : Int) : Pow (mag (unit p x y)) := by
  have a : Pow (N p*(N p*N (expo y))) :=
    (pow_radix p).mul ((pow_radix p).mul (pow_radix _))
  have := a.pos
  rw [show mag (unit p x y)=N p*(N p*N (expo y)) by unfold mag unit;split <;> omega]
  exact a

theorem regular (hp : 3≤p) (h : valid p x a) (hx : x≠0) (y : Int) :
    let u := unit p x y
    let R := N p*(N p*N (expo x+expo y))
    valid p (x*u) (a*u) ∧ R ≤ x*u ∧ x*u < 2*R := by
  intro u R
  have hu := unitPow p x y
  constructor
  · unfold valid Binary.Word Binary.strong at h ⊢
    rw [←Int.add_mul,commute hp u hu,commute hp u hu,commute hp u hu,h.1,h.2.1,h.2.2]
    exact ⟨rfl,rfl,rfl⟩
  have lo : N (expo x) ≤ mag x := Int.ofNat_le.mpr (Nat.log2_self_le (by omega))
  have hi : mag x < 2*N (expo x) := by
    have b : x.natAbs<2^(expo x+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at b;unfold mag N;omega
  let d := N p*(N p*N (expo y))
  have pd : 0<d := ((pow_radix p).mul ((pow_radix p).mul (pow_radix _))).pos
  have m : x*u=mag x*d := by
    unfold u unit d
    split
    · rw [Int.mul_neg,show mag x= -x by unfold mag;omega,Int.neg_mul]
    rw [show mag x=x by unfold mag;omega]
  have e : R=N (expo x)*d := by unfold R d;rw [nadd];ac_rfl
  rw [m,e,←Int.mul_assoc 2]
  exact ⟨Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt pd),
    Int.mul_lt_mul_of_pos_right hi pd⟩

def Pattern (p : Nat) (t : Bool) (x a y b : Int) :=
  let T := N (expo x+expo y)
  let G := N p*T
  let u := unit p x y
  let v := unit p y x
  Optimal t T G (N p*G) (x*u) (a*u) (y*v) (b*v)

theorem tableScale (t : Bool) (n z : Int) :
    refP t (n*(n*z)) (n*z) z = refP t (n*n) n 1*(z*z) ∧
    refE t (n*z) z = refE t n 1*(z*z) := by
  cases t <;> simp only [refP,refE,Bool.false_eq_true,↓reduceIte,Int.mul_one,
    Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
    Int.one_mul] <;> simp

theorem arbitrary (hp : 8≤p) (t : Bool) (vx : valid p x a) (vy : valid p y b)
    (nx : x≠0) (ny : y≠0) :
    let lhs := refP t (N p*N p) (N p) 1 * mag (loss p t x a y b)
    let rhs := refE t (N p) 1 * mag ((x+a)*(y+b))
    lhs ≤ rhs ∧ (lhs=rhs ↔ Pattern p t x a y b) := by
  intro lhs rhs
  let k := expo x+expo y
  let T := N k
  let G := N p*T
  let R := N p*G
  let u := unit p x y
  let v := unit p y x
  have h : 3≤p := by omega
  obtain ⟨fx,lx,ux⟩ := regular h vx nx y
  have r := regular h vy ny x
  dsimp only at r
  rw [Nat.add_comm (expo y)] at r
  obtain ⟨fy,ly,uy⟩ := r
  have s := scales p k h
  have sz := size s (show 256 ≤ radix p from radix_ge (k:=8) hp)
  have pos : 0 < (x*u+a*u)*(y*v+b*v) := by
    have px : 2*R-G ≤ 2*(x*u+a*u) := (input s lx ux (sameValid h fx)).sum
    have py : 2*R-G ≤ 2*(y*v+b*v) := (input s ly uy (sameValid h fy)).sum
    have g : 256*T≤G := sz.g
    have r : 256*G≤R := sz.r
    have l : 0<T := sz.tp
    exact Int.mul_pos (by omega) (by omega)
  let m := (T*T)*mag (u*v)
  have hu := unitPow p x y
  have hv := unitPow p y x
  have pm : 0<m := Int.mul_pos sz.tt (by rw [magnitudes];exact Int.mul_pos hu.pos hv.pos)
  have el : refP t R G T*mag (loss p t (x*u) (a*u) (y*v) (b*v)) = lhs*m := by
    rw [rescale h t _ _ _ _ hu hv,magnitudes,(tableScale t (N p) T).1]
    unfold lhs m;ac_rfl
  have er : refE t G T*((x*u+a*u)*(y*v+b*v)) = rhs*m := by
    have eq : (x*u+a*u)*(y*v+b*v)=mag ((x+a)*(y+b))*mag (u*v) := by
      rw [← magnitudes,show (x+a)*(y+b)*(u*v)=(x*u+a*u)*(y*v+b*v) by
        rw [←Int.add_mul,←Int.add_mul];ac_rfl]
      unfold mag;omega
    rw [eq,(tableScale t (N p) T).2]
    unfold rhs m;ac_rfl
  have main := maximum p k hp t _ _ _ _ fx fy lx ux ly uy
  constructor
  · apply Int.le_of_mul_le_mul_right _ pm;rw [←el,←er];exact main.1
  constructor
  · intro eq;apply main.2;exact el.trans ((congrArg (·*m) eq).trans er.symm)
  intro eq
  obtain ⟨_,_,_,_,_,_,den,num⟩ := attained p k hp t (x*u) (a*u) (y*v) (b*v) eq
  have pne : 0<refE t G T := (compareRef sz t).2.1
  change loss p t (x*u) (a*u) (y*v) (b*v) = refE t G T at num
  change (x*u+a*u)*(y*v+b*v)=refP t R G T at den
  have same : lhs*m=rhs*m := by
    rw [←el,←er,num,den,show mag (refE t G T)=refE t G T by unfold mag;omega,Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pm) same
theorem signedExample :
    valid 8 (-132096) (-510) ∧ valid 8 66560 255 ∧
    refP false (N 8*N 8) (N 8) 1 * mag (loss 8 false (-132096) (-510) 66560 255) =
      refE false (N 8) 1 * mag (((-132096:Int)+(-510))*(66560+255)) := by
  have h : valid 8 (-132096) (-510) ∧ valid 8 66560 255 := by
    unfold valid;decide +kernel
  refine ⟨h.1,h.2,?_⟩
  apply (arbitrary (by decide) false h.1 h.2 (by decide) (by decide)).2.mpr
  unfold Pattern Optimal
  simp only [Bool.false_eq_true,if_false,unit,expo,← Binary.lg_eq]
  decide +kernel
#print axioms signedExample
#print axioms arbitrary
end Products
