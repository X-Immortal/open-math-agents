import OMAReductions.R_oeis_a210642_R1_H2_R1

namespace OMA.A210642

/-- The entry at index `n / 2` supplies a modulus for the odd composite `n`. -/
def modulus (n : ℕ) : ℕ :=
  (#[
    0, 0, 0, 0, 17, 0, 0, 23, 0, 0, 31, 0,
    31, 31, 0, 0, 41, 59, 0, 43, 0, 0, 53, 0,
    67, 61, 0, 59, 67, 0, 0, 79, 79, 0, 79, 0,
    0, 83, 83, 0, 89, 0, 97, 101, 0, 97, 97, 139,
    0, 113, 0, 0, 109, 0, 0, 131, 0, 127, 137, 131,
    157, 157, 131, 0, 137, 0, 137, 139, 0, 0, 167, 149,
    167, 157, 0, 0, 157, 179, 0, 163, 173, 0, 181, 0,
    193, 181, 0, 179, 199, 0, 0, 197, 191, 199, 193, 0,
    0, 211, 0, 0, 229, 211, 211, 211, 229, 0, 227, 229,
    223, 227, 227, 0, 233, 0, 0, 239, 0, 257, 241, 0,
    0, 257, 269, 251, 271, 0, 257, 281, 0, 271, 271, 0,
    269, 271, 0, 0, 277, 307, 0, 293, 0, 0, 313, 311,
    293, 313, 0, 307, 353, 311, 307
  ] : Array ℕ).getD (n / 2) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checkModuli : ∀ n : Fin 302, 7 ≤ n.val → n.val % 2 = 1 → ¬ n.val.Prime →
    1 < modulus n.val ∧ modulus n.val < 2 * n.val ∧
    ∀ k : Fin n.val, 0 < k.val →
      k.val.factorial % modulus n.val ≠ n.val.factorial % modulus n.val := by
  decide +kernel

end OMA.A210642

theorem OMA.solution : OMA.R_oeis_a210642_R1_H2_R1.H1 := by
  intro n hn hbound hodd hcomp
  have hmod : n % 2 = 1 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  obtain ⟨hm, hlt, hsep⟩ := A210642.checkModuli ⟨n, by omega⟩ hn hmod hcomp
  exact ⟨A210642.modulus n, hm, hlt, fun k hk hkn => hsep ⟨k, hkn⟩ hk⟩
