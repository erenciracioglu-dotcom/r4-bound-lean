module

public import FourTermBound.DVBalanceNine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

theorem nine : Nine := by
  intro p e hp a
  by_cases h₀ : ∃ i, (p:ℤ)^e ∣ a i
  · obtain ⟨i,hi⟩ := h₀
    refine ⟨axis i,?_,by rwa [Nat.cast_pow,weighted_axis]⟩
    intro hh
    have he : (p:ℤ) ∣ 1 := by simpa [axis] using Matches.zero_iff.mp hh i
    exact hp.not_dvd_one (by exact_mod_cast he)
  push Not at h₀
  choose b u h using fun i => extract_power hp (h₀ i)
  obtain ⟨I,v,hI⟩ := five_same b
  let K := 2*e+v
  let k := fun j => (K - b (I j))/2
  have hk (j : Fin 5) : k j * 2 + b (I j) = K := by
    unfold k K
    have := (h (I j)).1
    have := hI j
    omega
  obtain ⟨y,hy,hz⟩ := balance hp e K (a:=fun i => a (I i)) (u:=fun i => u (I i))
    (fun i => (h (I i)).2.1) (fun i => (h (I i)).2.2) hk
  refine ⟨combine (fun i => axis (I i)) y,fun h' => hy (axes_free _ I.injective _ h'),?_⟩
  rwa [weighted_restrict,Nat.cast_pow]

/-- Simultaneous primitive isotropy to every finite precision. The nine extra
variables cost less than the spare dimensions of the DQ rank forecast. -/
theorem common_zeros : CommonZeros := nine.common

theorem linearizations : Linearizations := common_zeros.pairs.linearizations

end CY

namespace DQ

theorem local_motion : LocalMotion := CY.linearizations.frames.localMotion CY.ratios

theorem representation (C : ℕ) : Representation C :=
  (local_motion.prime (C:=C)).motion.representation

end DQ
end FourTerm
