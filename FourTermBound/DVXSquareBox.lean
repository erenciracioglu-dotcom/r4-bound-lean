module

public import Mathlib.Combinatorics.Additive.Energy
public import FourTermBound.DVXSquareCube
public import FourTermBound.DVXSquareFourier
public import FourTermBound.DVDGCharacters

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped Pointwise
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

/-- The zero extension to the padded group of a function on the box. -/
def lift (I : Box) (g : Pt I.n → ℂ) (u : Padded I) : ℂ :=
  ∑ x ∈ I.sites, if pad I x = u then g x else 0

lemma lift_sum (I : Box) (g : Pt I.n → ℂ) (F : Padded I → ℂ) :
    ∑ u, lift I g u * F u = ∑ x ∈ I.sites, g x * F (pad I x) := by
  unfold lift
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

/-- The zero extension at the image of a point near the box. There is no
wrap-around because the moduli are four times the sides. -/
lemma lift_at (I : Box) (g : Pt I.n → ℂ) {a : Pt I.n}
    (ha : ∀ i, -(I.H i : ℤ) < a i ∧ a i < 2 * (I.H i : ℤ)) :
    lift I g (pad I a) = if a ∈ I.sites then g a else 0 := by
  have key : ∀ s ∈ I.sites, pad I s = pad I a → s = a := by
    intro s hs he
    ext i
    apply pad_unique (m := I.H i) (congrFun he i)
    have h1 := ha i
    have h4 := (I.mem _).mp hs i
    omega
  unfold lift
  by_cases hm : a ∈ I.sites
  · simp only [hm,↓reduceIte]
    rw [sum_eq_single a]
    · simp only [↓reduceIte]
    · intro s hs hne
      simp only [show ¬ (pad I s = pad I a) from fun he => hne (key s hs he),↓reduceIte]
    · exact fun h => absurd hm h
  · simp only [hm,↓reduceIte]
    refine sum_eq_zero fun s hs => ?_
    have hne : ¬ (pad I s = pad I a) := fun he => hm (key s hs he ▸ hs)
    simp only [hne,↓reduceIte]

lemma lift_pad (I : Box) (g : Pt I.n → ℂ) {x : Pt I.n} (hx : x ∈ I.sites) :
    lift I g (pad I x) = g x := by
  have h := lift_at I g (a := x) (fun i => by
    have h1 := (I.mem _).mp hx i
    omega)
  rw [h]
  simp only [hx,↓reduceIte]

lemma lift_near (I : Box) (g : Pt I.n → ℂ) {x y z : Pt I.n}
    (hx : x ∈ I.sites) (hy : y ∈ I.sites) (hz : z ∈ I.sites) :
    lift I g (pad I (y + z - x)) = if y + z - x ∈ I.sites then g (y + z - x) else 0 := by
  apply lift_at
  intro i
  have h1 := (I.mem _).mp hx i
  have h2 := (I.mem _).mp hy i
  have h3 := (I.mem _).mp hz i
  simp only [Pi.add_apply,Pi.sub_apply]
  omega

/-- The parallelogram sum of the zero extensions is the sum over the
parallelograms of the box. -/
theorem square_lift (I : Box) (g₀ g₁ g₂ g₃ : Pt I.n → ℂ) :
    square (lift I g₀) (lift I g₁) (lift I g₂) (lift I g₃) =
      ∑ t ∈ quads I.sites, g₀ t.1 * g₁ t.2.1 * g₂ t.2.2 * g₃ (t.2.1 + t.2.2 - t.1) := by
  have hC (u v : Padded I) : ∑ w, lift I g₂ w * lift I g₃ (v + w - u) =
      ∑ z ∈ I.sites, g₂ z * lift I g₃ (v + pad I z - u) :=
    lift_sum I g₂ (fun w => lift I g₃ (v + w - u))
  have hB (u : Padded I) :
      ∑ v, ∑ w, lift I g₁ v * lift I g₂ w * lift I g₃ (v + w - u) =
        ∑ y ∈ I.sites, g₁ y * ∑ z ∈ I.sites, g₂ z * lift I g₃ (pad I y + pad I z - u) := by
    have h1 : ∑ v, ∑ w, lift I g₁ v * lift I g₂ w * lift I g₃ (v + w - u) =
        ∑ v, lift I g₁ v * ∑ z ∈ I.sites, g₂ z * lift I g₃ (v + pad I z - u) := by
      refine sum_congr rfl fun v _ => ?_
      rw [← hC u v,mul_sum]
      exact sum_congr rfl fun w _ => by ring
    exact h1.trans
      (lift_sum I g₁ (fun v => ∑ z ∈ I.sites, g₂ z * lift I g₃ (v + pad I z - u)))
  have hA : square (lift I g₀) (lift I g₁) (lift I g₂) (lift I g₃) =
      ∑ x ∈ I.sites, g₀ x * ∑ y ∈ I.sites, g₁ y * ∑ z ∈ I.sites,
        g₂ z * lift I g₃ (pad I y + pad I z - pad I x) := by
    have h1 : square (lift I g₀) (lift I g₁) (lift I g₂) (lift I g₃) =
        ∑ u, lift I g₀ u * ∑ y ∈ I.sites, g₁ y * ∑ z ∈ I.sites,
          g₂ z * lift I g₃ (pad I y + pad I z - u) := by
      unfold square
      refine sum_congr rfl fun u _ => ?_
      rw [← hB u,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by ring
    exact h1.trans (lift_sum I g₀ (fun u => ∑ y ∈ I.sites, g₁ y * ∑ z ∈ I.sites,
      g₂ z * lift I g₃ (pad I y + pad I z - u)))
  rw [hA]
  unfold quads
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_product,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← (pad I).map_add y z,← (pad I).map_sub (y + z) x,lift_near I g₃ hx hy hz]
  dsimp only
  split_ifs <;> ring

/-- Sums of two points of the box lie in the box of doubled sides. -/
lemma sum_sites_card (I : Box) : (I.sites + I.sites).card ≤ 2^I.n * I.sites.card := by
  have hsub : I.sites + I.sites ⊆ Fintype.piFinset fun i => Ico (0:ℤ) (2 * (I.H i : ℤ)) := by
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hu
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := (I.mem x).mp hx i
    have h2 := (I.mem y).mp hy i
    rw [mem_Ico,Pi.add_apply]
    omega
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [I.card,Fintype.card_piFinset]
  simp only [Int.card_Ico,sub_zero]
  have he (i : Fin I.n) : (2 * (I.H i : ℤ)).toNat = 2 * I.H i := by omega
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

/-- Additive quadruples of a set give parallelograms. -/
lemma energy_le_quads {n : ℕ} (S : Finset (Pt n)) : S.addEnergy S ≤ (quads S).card := by
  unfold Finset.addEnergy
  have hinj : Set.InjOn (fun e : (Pt n × Pt n) × Pt n × Pt n => (e.1.2,e.1.1,e.2.1))
      ↑(((S ×ˢ S) ×ˢ S ×ˢ S).filter fun x => x.1.1 + x.2.1 = x.1.2 + x.2.2) := by
    intro e he e' he' h
    have h1 := (mem_filter.mp (mem_coe.mp he)).2
    have h2 := (mem_filter.mp (mem_coe.mp he')).2
    have a2 : e.1.2 = e'.1.2 := congrArg Prod.fst h
    have a1 : e.1.1 = e'.1.1 := congrArg (fun t : Pt n × Pt n × Pt n => t.2.1) h
    have b1 : e.2.1 = e'.2.1 := congrArg (fun t : Pt n × Pt n × Pt n => t.2.2) h
    have b2 : e.2.2 = e'.2.2 := by
      have k1 : e.2.2 = e.1.1 + e.2.1 - e.1.2 := eq_sub_of_add_eq' h1.symm
      have k2 : e'.2.2 = e'.1.1 + e'.2.1 - e'.1.2 := eq_sub_of_add_eq' h2.symm
      rw [k1,k2,a1,a2,b1]
    exact Prod.ext (Prod.ext a1 a2) (Prod.ext b1 b2)
  rw [← card_image_of_injOn hinj]
  apply card_le_card
  intro t ht
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  obtain ⟨hm,heq⟩ := mem_filter.mp he
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  obtain ⟨ha1,ha2⟩ := mem_product.mp hp
  obtain ⟨hb1,hb2⟩ := mem_product.mp hq
  refine mem_quads.mpr ⟨⟨ha2,ha1,hb1⟩,?_⟩
  have k : e.1.1 + e.2.1 - e.1.2 = e.2.2 := (eq_sub_of_add_eq' heq.symm).symm
  show e.1.1 + e.2.1 - e.1.2 ∈ S
  rw [k]
  exact hb2

/-- A box has many parallelograms. -/
theorem quads_count (I : Box) : I.sites.card^3 ≤ 2^I.n * (quads I.sites).card := by
  have h : I.sites.card * I.sites.card^3 ≤ I.sites.card * (2^I.n * (quads I.sites).card) := by
    calc I.sites.card * I.sites.card^3 = I.sites.card^2 * I.sites.card^2 := by ring
      _ ≤ (I.sites + I.sites).card * I.sites.addEnergy I.sites :=
          le_card_add_mul_addEnergy I.sites I.sites
      _ ≤ (2^I.n * I.sites.card) * (quads I.sites).card :=
          Nat.mul_le_mul (sum_sites_card I) (energy_le_quads I.sites)
      _ = I.sites.card * (2^I.n * (quads I.sites).card) := by ring
  exact Nat.le_of_mul_le_mul_left h I.card_pos

end DX
end FourTerm
