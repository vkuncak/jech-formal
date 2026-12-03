import Lake
open Lake DSL

package jech where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

require «con-leche» from "vendor/con-leche"

@[default_target]
lean_lib Jech where
  roots := #[`Jech]

@[default_target]
lean_lib JechAudit where
  roots := #[`Jech.Chapter01.Audit, `Jech.Audit]
