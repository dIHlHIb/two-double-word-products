import Products

-- The repeated block normalizes polynomial products and then lets omega settle the linear
-- combination of n, n², n³ and n⁴, using n ≥ 256.
open Binary
namespace Products
theorem third {p : Nat} (hp : 8 ≤ p) :
    let n := N p
    let x := n*n + 2*n
    let a := n-3
    let b := n-2
    valid p x a ∧ valid p x b ∧
    loss p true x a x b = 4*n*n-15*n+6 := by
  let n := N p
  have ha : 256 ≤ n := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have d : 2 ∣ n := Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (show 1 ≤ p by omega))
  have hn : 2*(n/2) = n := by omega
  have pos : 0 ≤ n := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right ha pos
  have h3 := Int.mul_le_mul_of_nonneg_right h2 pos
  have h4 := Int.mul_le_mul_of_nonneg_right h3 pos
  rw [Int.mul_assoc] at h3
  rw [Int.mul_assoc 256 n, Int.mul_assoc 256] at h4
  unfold n at ha pos h2 h3 h4 hn
  have wx : Word p (n*n+2*n) := by
    apply block (k:=p) (n/2+1) <;> (unfold n
                                    try rw [Int.mul_add 2, hn]
                                    try rw [hn]
                                    try rw [Int.mul_sub 2, hn]
                                    try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                     Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                     show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                     show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                     show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                     show (15:Int) = 8+6+1 by decide]
                                    all_goals omega)
  have ax : rn p (n*n+2*n+(n-3)) = n*n+2*n := by
    apply block (k:=p) (n/2+1) <;> (unfold n
                                    try rw [Int.mul_add 2, hn]
                                    try rw [hn]
                                    try rw [Int.mul_sub 2, hn]
                                    try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                     Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                     show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                     show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                     show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                     show (15:Int) = 8+6+1 by decide]
                                    all_goals omega)
  have bx : rn p (n*n+2*n+(n-2)) = n*n+2*n := by
    apply block (k:=p) (n/2+1) <;> (unfold n
                                    try rw [Int.mul_add 2, hn]
                                    try rw [hn]
                                    try rw [Int.mul_sub 2, hn]
                                    try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                     Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                     show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                     show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                     show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                     show (15:Int) = 8+6+1 by decide]
                                    all_goals omega)
  have wa : Word p (n-3) := by
    apply rn_small; unfold n; unfold N at ha ⊢; omega
  have wb : Word p (n-2) := by
    apply rn_small; unfold n; unfold N at ha ⊢; omega
  have hh : rn p ((n*n+2*n)*(n*n+2*n)) = n*n*n*n+4*n*n*n := by
    apply block (k:=p+p+p) (n/2+2) <;> (unfold n
                                        try rw [Int.mul_add 2, hn]
                                        try rw [hn]
                                        try rw [Int.mul_sub 2, hn]
                                        try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                         Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                         show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                         show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                         show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                         show (15:Int) = 8+6+1 by decide]
                                        all_goals omega)
  have r : rn p ((n-3)*(n-2)) = n*n-5*n := by
    apply block2 hp (k:=p) (n-5) <;> (unfold n
                                      try rw [Int.mul_add 2, hn]
                                      try rw [hn]
                                      try rw [Int.mul_sub 2, hn]
                                      try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                       Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                       show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                       show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                       show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                       show (15:Int) = 8+6+1 by decide]
                                      all_goals omega)
  have q : rn p ((n*n+2*n)*(n-2)+(n*n-5*n)) = n*n*n := by
    apply block (k:=p+p) (n/2) <;> (unfold n
                                    try rw [Int.mul_add 2, hn]
                                    try rw [hn]
                                    try rw [Int.mul_sub 2, hn]
                                    try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                     Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                     show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                     show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                     show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                     show (15:Int) = 8+6+1 by decide]
                                    all_goals omega)
  have j : rn p ((n-3)*(n*n+2*n)+n*n*n) = 2*n*n*n-2*n*n := by
    apply block (k:=p+p) (n-1) <;> (unfold n
                                    try rw [Int.mul_add 2, hn]
                                    try rw [hn]
                                    try rw [Int.mul_sub 2, hn]
                                    try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                     Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                     show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                     show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                     show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                     show (15:Int) = 8+6+1 by decide]
                                    all_goals omega)
  have z : rn p (n*n*n*n+6*n*n*n) = n*n*n*n+6*n*n*n := by
    apply block (k:=p+p+p) (n/2+3) <;> (unfold n
                                        try rw [Int.mul_add 2, hn]
                                        try rw [hn]
                                        try rw [Int.mul_sub 2, hn]
                                        try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                         Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                         show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                         show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                         show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                         show (15:Int) = 8+6+1 by decide]
                                        all_goals omega)
  have d2 : rn p (2*n*n*n) = 2*n*n*n := by
    have ht := rn_scale (p:=p) (by omega) 2 (p+p+p)
    rw [show rn p 2 = 2 from rn_small _ (by unfold N at ha; omega), powN, nadd, nadd,
      ← Int.mul_assoc, ← Int.mul_assoc] at ht
    exact ht
  refine ⟨⟨wx,wa,ax⟩,⟨wx,wb,bx⟩,?_⟩
  change loss p true (n*n+2*n) (n-3) (n*n+2*n) (n-2) = 4*n*n-15*n+6
  have he : (n*n+2*n)*(n*n+2*n)-(n*n*n*n+4*n*n*n) = 4*n*n := by (unfold n
                                                                 try rw [Int.mul_add 2, hn]
                                                                 try rw [hn]
                                                                 try rw [Int.mul_sub 2, hn]
                                                                 try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                                                  Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                                                  show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                                                  show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                                                  show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                                                  show (15:Int) = 8+6+1 by decide]
                                                                 all_goals omega)
  have w : rn p (4*n*n+(2*n*n*n-2*n*n)) = 2*n*n*n := by
    rw [show 4*n*n+(2*n*n*n-2*n*n) = 2*n*n*n+2*n*n by (unfold n
                                                       try rw [Int.mul_add 2, hn]
                                                       try rw [hn]
                                                       try rw [Int.mul_sub 2, hn]
                                                       try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                                        Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                                        show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                                        show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                                        show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                                        show (15:Int) = 8+6+1 by decide]
                                                       all_goals omega)]
    exact midpoint hp
  simp only [loss, product, fast, if_true, hh, he, r, q, j, w]
  rw [show n*n*n*n+4*n*n*n+2*n*n*n = n*n*n*n+6*n*n*n by (unfold n
                                                         try rw [Int.mul_add 2, hn]
                                                         try rw [hn]
                                                         try rw [Int.mul_sub 2, hn]
                                                         try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                                          Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                                          show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                                          show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                                          show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                                          show (15:Int) = 8+6+1 by decide]
                                                         all_goals omega),
    z, show n*n*n*n+6*n*n*n-(n*n*n*n+4*n*n*n) = 2*n*n*n by (unfold n
                                                            try rw [Int.mul_add 2, hn]
                                                            try rw [hn]
                                                            try rw [Int.mul_sub 2, hn]
                                                            try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                                                             Int.one_mul, Int.mul_one, ← Int.mul_assoc,
                                                             show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
                                                             show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
                                                             show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
                                                             show (15:Int) = 8+6+1 by decide]
                                                            all_goals omega),
    d2, Int.sub_self, rn_zero, Int.add_zero]
  (unfold n
   try rw [Int.mul_add 2, hn]
   try rw [hn]
   try rw [Int.mul_sub 2, hn]
   try simp only [nadd, show N 1 = 2 by decide, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
    Int.one_mul, Int.mul_one, ← Int.mul_assoc,
    show (2:Int) = 1+1 by decide, show (3:Int) = 2+1 by decide,
    show (4:Int) = 2+2 by decide, show (5:Int) = 4+1 by decide,
    show (6:Int) = 4+2 by decide, show (8:Int) = 4+4 by decide,
    show (15:Int) = 8+6+1 by decide]
   all_goals omega)

#print axioms third

def samples (p : Nat) :=
  let n := N p
  let x := n*n+2*n
  let y := n*n+4*n
  (loss p false x (n-1) y (n-1), loss p true x (n-3) x (n-2))
#eval samples 24
#eval samples 53
end Products
