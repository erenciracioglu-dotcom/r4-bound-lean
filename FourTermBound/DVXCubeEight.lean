module

public import FourTermBound.DVXCubeCauchy
public import FourTermBound.DVXQuadPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

/-- The product of eight functions over the corners of a 3-cube, in the
order of the faces used for the cube average. -/
def eightTerm {n : ℕ} (g : Face 3 → Pt n → ℂ) (q : (Pt n × Pt n × Pt n) × Pt n) : ℂ :=
  g ∅ q.1.1 * g {0} q.1.2.1 * g {1} q.1.2.2 * g {0,1} (q.1.2.1 + q.1.2.2 - q.1.1) *
    (g {2} q.2 * (g {0,2} (q.2 + (q.1.2.1 - q.1.1)) *
      g {1,2} (q.2 + (q.1.2.2 - q.1.1)) *
      g univ (q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1))))

lemma lift_le_one (I : Box) {g : Pt I.n → ℂ} (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1)
    (u : Padded I) : ‖lift I g u‖ ≤ 1 := by
  by_cases h : ∃ x ∈ I.sites, pad I x = u
  · obtain ⟨x,hx,rfl⟩ := h
    rw [lift_pad I g hx]
    exact hg x hx
  · have h0 : lift I g u = 0 := by
      unfold lift
      refine sum_eq_zero fun x hx => ?_
      have hne : ¬ pad I x = u := fun he => h ⟨x,hx,he⟩
      simp only [hne,↓reduceIte]
    rw [h0,norm_zero]
    exact zero_le_one

lemma padded_size (I : Box) :
    (Fintype.card (Padded I) : ℝ) = 4^I.n * (I.sites.card : ℝ) := by
  rw [padded_card,Box.card,Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

/-- The sum over the fourth direction for four functions, for a fixed
parallelogram of the box. -/
lemma eight_inner (I : Box) (g₀ g₁ g₂ g₃ : Pt I.n → ℂ) {a b c d : Pt I.n}
    (ha : a ∈ I.sites) (hb : b ∈ I.sites) (hc : c ∈ I.sites) (hd : d ∈ I.sites) :
    ∑ h, lift I g₀ (pad I a + h) * lift I g₁ (pad I b + h) *
        lift I g₂ (pad I c + h) * lift I g₃ (pad I d + h) =
    ∑ e ∈ I.sites, g₀ e *
      ((if e + (b - a) ∈ I.sites then g₁ (e + (b - a)) else 0) *
       (if e + (c - a) ∈ I.sites then g₂ (e + (c - a)) else 0) *
       (if e + (d - a) ∈ I.sites then g₃ (e + (d - a)) else 0)) := by
  have h1 : ∀ h : Padded I,
      lift I g₀ (pad I a + h) * lift I g₁ (pad I b + h) *
        lift I g₂ (pad I c + h) * lift I g₃ (pad I d + h) =
      lift I g₀ (pad I a + h) *
        (lift I g₁ (pad I a + h + pad I (b - a)) * lift I g₂ (pad I a + h + pad I (c - a)) *
          lift I g₃ (pad I a + h + pad I (d - a))) := by
    intro h
    have eb : pad I a + h + pad I (b - a) = pad I b + h := by
      rw [map_sub]
      abel
    have ec : pad I a + h + pad I (c - a) = pad I c + h := by
      rw [map_sub]
      abel
    have ed : pad I a + h + pad I (d - a) = pad I d + h := by
      rw [map_sub]
      abel
    rw [eb,ec,ed]
    ring
  refine (sum_congr rfl (fun h _ => h1 h)).trans ((lift_shift_sum I g₀
    (fun u => lift I g₁ (u + pad I (b - a)) * lift I g₂ (u + pad I (c - a)) *
      lift I g₃ (u + pad I (d - a))) (pad I a)).trans (sum_congr rfl fun e he => ?_))
  show g₀ e * (lift I g₁ (pad I e + pad I (b - a)) * lift I g₂ (pad I e + pad I (c - a)) *
    lift I g₃ (pad I e + pad I (d - a))) = _
  rw [← map_add,← map_add,← map_add,lift_at I g₁ (near_range I ha hb he),
    lift_at I g₂ (near_range I ha hc he),lift_at I g₃ (near_range I ha hd he)]

/-- The 3-cube sum of eight zero extensions is the sum over the 3-cubes of
the box. -/
theorem eight_lift (I : Box) (g : Face 3 → Pt I.n → ℂ) :
    eightSum (lift I (g ∅)) (lift I (g {0})) (lift I (g {1})) (lift I (g {0,1}))
      (lift I (g {2})) (lift I (g {0,2})) (lift I (g {1,2})) (lift I (g univ)) =
      ∑ q ∈ octs I.sites, eightTerm g q := by
  have e : ∀ (h : Padded I) (p r : Pt I.n → ℂ),
      (fun x => lift I p x * lift I r (x + h)) =
        lift I (fun a => p a * lift I r (pad I a + h)) := fun h p r =>
    funext fun u => lift_mul I p (fun v => lift I r (v + h)) u
  have h1 : ∀ h : Padded I,
      square (fun x => lift I (g ∅) x * lift I (g {2}) (x + h))
        (fun x => lift I (g {0}) x * lift I (g {0,2}) (x + h))
        (fun x => lift I (g {1}) x * lift I (g {1,2}) (x + h))
        (fun x => lift I (g {0,1}) x * lift I (g univ) (x + h)) =
      ∑ t ∈ quads I.sites,
        (g ∅ t.1 * g {0} t.2.1 * g {1} t.2.2 * g {0,1} (t.2.1 + t.2.2 - t.1)) *
        (lift I (g {2}) (pad I t.1 + h) * lift I (g {0,2}) (pad I t.2.1 + h) *
          lift I (g {1,2}) (pad I t.2.2 + h) *
          lift I (g univ) (pad I (t.2.1 + t.2.2 - t.1) + h)) := by
    intro h
    rw [e h (g ∅) (g {2}),e h (g {0}) (g {0,2}),e h (g {1}) (g {1,2}),
      e h (g {0,1}) (g univ),square_lift]
    exact sum_congr rfl fun t _ => by ring
  have h2 : ∀ t ∈ quads I.sites,
      ∑ h, lift I (g {2}) (pad I t.1 + h) * lift I (g {0,2}) (pad I t.2.1 + h) *
          lift I (g {1,2}) (pad I t.2.2 + h) *
          lift I (g univ) (pad I (t.2.1 + t.2.2 - t.1) + h) =
      ∑ e ∈ I.sites, g {2} e *
        ((if e + (t.2.1 - t.1) ∈ I.sites then g {0,2} (e + (t.2.1 - t.1)) else 0) *
         (if e + (t.2.2 - t.1) ∈ I.sites then g {1,2} (e + (t.2.2 - t.1)) else 0) *
         (if e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ I.sites then
           g univ (e + (t.2.1 + t.2.2 - t.1 - t.1)) else 0)) := by
    intro t ht
    obtain ⟨⟨ha,hb,hc⟩,hd⟩ := mem_quads.mp ht
    exact eight_inner I (g {2}) (g {0,2}) (g {1,2}) (g univ) ha hb hc hd
  have h3 : ∀ (t : Pt I.n × Pt I.n × Pt I.n) (e : Pt I.n),
      (g ∅ t.1 * g {0} t.2.1 * g {1} t.2.2 * g {0,1} (t.2.1 + t.2.2 - t.1)) *
        (g {2} e *
          ((if e + (t.2.1 - t.1) ∈ I.sites then g {0,2} (e + (t.2.1 - t.1)) else 0) *
           (if e + (t.2.2 - t.1) ∈ I.sites then g {1,2} (e + (t.2.2 - t.1)) else 0) *
           (if e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ I.sites then
             g univ (e + (t.2.1 + t.2.2 - t.1 - t.1)) else 0))) =
      if e + (t.2.1 - t.1) ∈ I.sites ∧ e + (t.2.2 - t.1) ∈ I.sites ∧
          e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ I.sites then eightTerm g (t,e) else 0 := by
    intro t e
    unfold eightTerm
    by_cases c1 : e + (t.2.1 - t.1) ∈ I.sites <;>
    by_cases c2 : e + (t.2.2 - t.1) ∈ I.sites <;>
    by_cases c3 : e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ I.sites <;>
    simp only [c1,c2,c3,↓reduceIte,and_self,and_true,and_false,mul_zero,zero_mul]
  unfold eightSum
  rw [sum_congr rfl (fun h _ => h1 h),sum_comm]
  unfold octs
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_sum,h2 t ht,mul_sum]
  exact sum_congr rfl fun e _ => h3 t e

lemma cubeSum_nonneg {G : Type} [AddCommGroup G] [Fintype G] (C : Pairing G) (v : G → ℂ) :
    0 ≤ cubeSum v := by
  rw [cubeSum_energy C v]
  exact mul_nonneg (by positivity) (sum_nonneg fun k _ => energy_nonneg C _)

lemma ratio16 {L O K c s : ℝ} (hc : 0 < c) (hO : 0 < O) (hK : 0 ≤ K)
    (h1 : L^16 ≤ (c*s)^64 * K) (h2 : s^4 ≤ c^4 * O) : (L/O)^16 ≤ c^128 * K := by
  rw [div_pow,div_le_iff₀ (pow_pos hO 16)]
  have h3 : s^64 ≤ c^64 * O^16 := by
    calc s^64 = (s^4)^16 := by ring
      _ ≤ (c^4 * O)^16 := pow_le_pow_left₀ (by positivity) h2 16
      _ = c^64 * O^16 := by ring
  calc L^16 ≤ (c*s)^64 * K := h1
    _ = c^64 * K * s^64 := by ring
    _ ≤ c^64 * K * (c^64 * O^16) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_pos hc 64).le hK)
    _ = c^128 * K * O^16 := by ring

/-- The average over the 3-cubes of the box of a product of eight bounded
functions is controlled by the normalized 3-cube sum of the zero extension
of the last one. -/
theorem box_cube_bound (I : Box) (g : Face 3 → Pt I.n → ℂ)
    (hg : ∀ s, ∀ x ∈ I.sites, ‖g s x‖ ≤ 1) :
    ‖cavg (octs I.sites) (eightTerm g)‖^16 ≤ ((4:ℝ)^I.n)^128 *
      (cubeSum (lift I (g univ)) / (Fintype.card (Padded I) : ℝ)^4) := by
  have hs : (0:ℝ) < I.sites.card := by exact_mod_cast I.card_pos
  have hO : (0:ℝ) < (octs I.sites).card := by
    exact_mod_cast card_pos.mpr (octs_nonempty ⟨_,I.origin⟩)
  have hN := padded_size I
  have hN4 : (0:ℝ) < (Fintype.card (Padded I) : ℝ)^4 := by
    rw [hN]
    positivity
  have hK := cubeSum_nonneg (pairing I) (lift I (g univ))
  have hΛ := eight_bound (pairing I) (lift_le_one I (hg ∅)) (lift_le_one I (hg {0}))
    (lift_le_one I (hg {1})) (lift_le_one I (hg {0,1})) (lift_le_one I (hg {2}))
    (lift_le_one I (hg {0,2})) (lift_le_one I (hg {1,2})) (lift_le_one I (hg univ))
  rw [eight_lift] at hΛ
  have h1 : ‖∑ q ∈ octs I.sites, eightTerm g q‖^16 ≤
      ((4:ℝ)^I.n * (I.sites.card : ℝ))^64 *
        (cubeSum (lift I (g univ)) / (Fintype.card (Padded I) : ℝ)^4) := by
    refine hΛ.trans_eq ?_
    have e4 : (Fintype.card (Padded I) : ℝ)^4 *
        (cubeSum (lift I (g univ)) / (Fintype.card (Padded I) : ℝ)^4) =
        cubeSum (lift I (g univ)) := mul_div_cancel₀ _ hN4.ne'
    calc (Fintype.card (Padded I) : ℝ)^60 * cubeSum (lift I (g univ))
        = (Fintype.card (Padded I) : ℝ)^60 * ((Fintype.card (Padded I) : ℝ)^4 *
            (cubeSum (lift I (g univ)) / (Fintype.card (Padded I) : ℝ)^4)) := by rw [e4]
      _ = (Fintype.card (Padded I) : ℝ)^64 *
            (cubeSum (lift I (g univ)) / (Fintype.card (Padded I) : ℝ)^4) := by ring
      _ = ((4:ℝ)^I.n * (I.sites.card : ℝ))^64 *
            (cubeSum (lift I (g univ)) / (Fintype.card (Padded I) : ℝ)^4) := by rw [hN]
  have h2 : (I.sites.card : ℝ)^4 ≤ ((4:ℝ)^I.n)^4 * ((octs I.sites).card : ℝ) := by
    have hb := box_eighth I (fun _ => (1:ℂ))
    have e1 : ∑ _x ∈ I.sites, (1:ℂ) = ((I.sites.card : ℝ) : ℂ) := by
      rw [sum_const,nsmul_eq_mul,mul_one,Complex.ofReal_natCast]
    have e2 : ∑ q ∈ octs I.sites, octTerm (fun _ : Pt I.n => (1:ℂ)) q =
        (((octs I.sites).card : ℝ) : ℂ) := by
      have e3 : ∀ q, octTerm (fun _ : Pt I.n => (1:ℂ)) q = 1 := fun q => by
        simp [octTerm]
      rw [sum_congr rfl (fun q _ => e3 q),sum_const,nsmul_eq_mul,mul_one,
        Complex.ofReal_natCast]
    rw [e1,e2,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _),hN] at hb
    have h8 : (I.sites.card : ℝ)^4 * (I.sites.card : ℝ)^4 ≤
        (I.sites.card : ℝ)^4 * (((4:ℝ)^I.n)^4 * ((octs I.sites).card : ℝ)) := by
      calc (I.sites.card : ℝ)^4 * (I.sites.card : ℝ)^4 = (I.sites.card : ℝ)^8 := by ring
        _ ≤ ((4:ℝ)^I.n * (I.sites.card : ℝ))^4 * ((octs I.sites).card : ℝ) := hb
        _ = (I.sites.card : ℝ)^4 * (((4:ℝ)^I.n)^4 * ((octs I.sites).card : ℝ)) := by ring
    exact le_of_mul_le_mul_left h8 (pow_pos hs 4)
  rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hO]
  exact ratio16 (by positivity) hO (div_nonneg hK hN4.le) h1 h2

end DX
end FourTerm
