import Mathlib

open SimpleGraph

universe u

noncomputable def cutChainConnectedSetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {S : Set V // (G.induce S).Connected}

noncomputable def cutChainCutCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // ¬ (G.induce ({v}ᶜ : Set V)).Connected}

/-- The spine has `length + 1` vertices. Each gadget contributes its non-root vertices. -/
abbrev CutChainVertex (p length q : ℕ) := Fin (length + 1) ⊕ (Fin p ⊕ Fin q)

/-- One orientation of the edges of the spine and its two rooted gadgets. -/
def cutChainArc (p length q : ℕ) : CutChainVertex p length q → CutChainVertex p length q → Prop
  | .inl i, .inl j => i.val + 1 = j.val
  | .inl i, .inr (.inl j) => i.val = 0 ∧ (p ≤ 2 ∨ j.val = 0 ∨ j.val + 1 = p)
  | .inl i, .inr (.inr j) => i.val = length ∧ (q ≤ 2 ∨ j.val = 0 ∨ j.val + 1 = q)
  | .inr (.inl i), .inr (.inl j) => 3 ≤ p ∧ i.val + 1 = j.val
  | .inr (.inr i), .inr (.inr j) => 3 ≤ q ∧ i.val + 1 = j.val
  | _, _ => False

def cutChainGraph (p length q : ℕ) : SimpleGraph (CutChainVertex p length q) :=
  SimpleGraph.fromRel (cutChainArc p length q)

/-- The scores obtained by evaluating the explicit chains at the prescribed order and cut count. -/
def cutChainCandidateScores (n c : ℕ) : Set ℕ :=
  {m | ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
    cutChainConnectedSetCount (cutChainGraph p (c - 1) q) = m}

def cutChainFeasibleScores (n c : ℕ) : Set ℕ :=
  {m | ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧
    Nat.card V = n ∧ cutChainCutCount G = c ∧ cutChainConnectedSetCount G = m}

def wishpool_target_prop : Prop :=
  ∀ n c : ℕ, 3 ≤ n → 1 ≤ c → c ≤ n - 2 →
    ∃ m : ℕ, IsLeast (cutChainCandidateScores n c) m ∧
      IsLeast (cutChainFeasibleScores.{u} n c) m ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected →
        Nat.card V = n → cutChainCutCount G = c →
        (cutChainConnectedSetCount G = m ↔
          ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
            cutChainConnectedSetCount (cutChainGraph p (c - 1) q) = m ∧
            Nonempty (G ≃g cutChainGraph p (c - 1) q))
