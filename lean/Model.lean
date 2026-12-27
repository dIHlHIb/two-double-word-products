import Scale
import Products
namespace Budget
open Dyadic
set_option linter.unusedVariables false
def Valid (N x a : Int) := Word N x ∧ Word N a ∧ rn N (x+a) = x
variable {N T G R O x a y b : Int}

theorem liftScale (s : Scale N T G R O) :
    Scale N (T*G) (G*G) (G*R) (R*R) := by
  have e : R*G = G*R := Int.mul_comm ..
  have m : 8*(G*R) ∣ R*R := by rw [←Int.mul_assoc]; exact factor s.du
  refine ⟨s.n,s.bits,s.pt.mul s.pg,s.pg.mul s.pg,s.pg.mul s.pu,s.pu.mul s.pu,
    by rw [←Int.mul_assoc,s.tg],by rw [←Int.mul_assoc,s.gu,e],
    by rw [←Int.mul_assoc,s.gu],?_,?_,m,?_⟩
  · rw [←Int.mul_assoc]; exact factor s.dg
  · rw [←Int.mul_assoc,←e]; exact factor s.du
  · intro h; rw [←Int.mul_assoc,←e]; exact factor (s.big h)
theorem magMul (x : Int) {y : Int} (hy : 0 ≤ y) : mag (x*y) = mag x*y := by
  by_cases h : 0 ≤ x
  · rw [show mag (x*y) = x*y by have := Int.mul_nonneg h hy; unfold mag; omega,
        show mag x=x by unfold mag; omega]
  · have := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ 0) hy
    rw [Int.zero_mul] at this
    rw [show mag x = -x by unfold mag; omega,Int.neg_mul]
    unfold mag; omega

structure Input (N G R x a : Int) : Prop where
  lo : R ≤ x
  hi : x ≤ 2*R-2*G
  gr : 2*G ∣ x
  low : mag a ≤ G
  fmt : Word N a
  valid : rn N (x+a) = x
  sum : 2*R-G ≤ 2*(x+a)
  gap : x = R ∨ R+2*G ≤ x

theorem input (s : Scale N T G R O) (xl : R ≤ x) (xu : x < 2*R)
    (v : Valid N x a) : Input N G R x a := by
  have z := s.sizes
  have d := v.1.grid s.n s.pg.twice (by rw [scale_mul 2 s.gu]; unfold mag; omega)
  have dr := dc (by decide : (2:Int) ∣ 8) s.du
  have dx := Int.le_of_dvd (show 0 < 2*R-x by omega) (Int.dvd_sub (dm dr 2) d)
  have j := low s.n s.pg.twice (scale_mul 2 s.gu) v.2.2 (by unfold mag; omega)
  refine ⟨xl,by omega,d,by omega,v.2.1,v.2.2,?_,?_⟩
  · by_cases h : x+a ≥ R
    · omega
    have k := (bound s.n s.pg s.gu (x:=x+a) (by have := bounds a; unfold mag; omega)).1
    rw [v.2.2] at k; have := bounds (x+a-x); omega
  · by_cases h : x=R
    · exact .inl h
    have := Int.le_of_dvd (show 0 < x-R by omega) (Int.dvd_sub d dr); omega

theorem shifted (p : Pow G) (w : Word N x) : Word N (x*G) := by
  obtain ⟨d,k,l,h⟩ := w
  refine ⟨_,k.mul p,factor l,?_⟩
  rw [magMul _ (Int.le_of_lt p.pos),←Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p.pos)

theorem mulGrid {c d : Int} (u : a ∣ b) (v : c ∣ d) : a*c ∣ b*d :=
  Int.dvd_trans (factor (c:=c) u) (by rw [Int.mul_comm b c,Int.mul_comm b d]; exact factor v)


-- The grid and binade implementations agree, including negative ties.
theorem same (p : Nat) (hp : 3 ≤ p) (x : Int) :
    Binary.rn p x = rn (radix p) x := by
  have s := scales p 0 hp
  have n := s.n
  by_cases hx : x.natAbs < 2^p
  · rw [show Binary.rn p x=x from Binary.rn_small _ hx]
    exact (Word.fix ⟨1,Pow.one,Int.one_dvd _,by rw [Int.mul_one]; unfold mag radix; omega⟩ n).symm
  let k := x.natAbs.log2-p
  have hn : x.natAbs ≠ 0 := by have := Nat.pow_pos (n:=p) (by decide : 0 < 2); omega
  have hl := (Nat.le_log2 hn).mpr (Nat.le_of_not_gt hx)
  have e : p+k=x.natAbs.log2 := by unfold k; omega
  have l : 2^(p+k) ≤ x.natAbs := e.symm ▸ Nat.log2_self_le hn
  have u : x.natAbs < 2^(p+k+1) := by rw [e]; exact Nat.lt_log2_self
  have sh := Binary.shift_binade l u
  have m : Cell (radix (k+1)) x (rn (radix p) x) := by
    apply in_binade n (pow_radix _)
    · rw [show radix p*radix (k+1) = radix (p+k+1) by
        rw [Nat.add_assoc]; unfold radix; rw [Nat.pow_add _ p,Int.ofNat_mul]]
      unfold radix mag; rw [Nat.pow_succ]; omega
    · change (↑x.natAbs:Int) < ↑(2^p:Nat)*↑(2^(k+1):Nat)
      rw [←Int.ofNat_mul,←Nat.pow_add,←Nat.add_assoc]; omega
  apply Cell.unique (pow_radix (k+1)).pos _ m
  unfold Binary.rn Binary.rnWith
  rw [sh]
  have eg : Binary.grid Binary.even (2^(k+1)) x = quant (radix (k+1)) x := by
    unfold Binary.grid Binary.even quant radix
    dsimp only
    simp only [beq_iff_eq]
    split <;> split <;> first | rfl | omega
  rw [eg]
  exact cell (pow_radix _).pos _

theorem sameValid {p : Nat} (hp : 3 ≤ p) (v : Products.valid p x a) :
    Valid (radix p) x a := by
  have n := (scales p 0 hp).n
  obtain ⟨h,i,j⟩ := v
  unfold Binary.Word at h i
  unfold Binary.strong at j
  rw [same p hp] at h i j
  exact ⟨h ▸ rounded n x,i ▸ rounded n a,j⟩

def evaluate (N : Int) (third : Bool) (x a y b : Int) :=
  let h := rn N (x*y)
  let j := if third then rn N (a*y+rn N (x*b+rn N (a*b)))
           else rn N (rn N (x*b)+rn N (a*y))
  fast N h (rn N (x*y-h+j))

theorem sameRun {p : Nat} (hp : 3 ≤ p) (t : Bool) :
    Products.product p t x a y b = evaluate (radix p) t x a y b := by
  cases t <;> simp only [Products.product,Products.fast,evaluate,fast,same p hp,
      Bool.false_eq_true,if_false,if_true]
#print axioms sameRun
end Budget
