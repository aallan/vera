# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in Vera, please report it responsibly.

**Do not open a public issue.** Instead, use one of these channels:

1. **GitHub private vulnerability reporting** (preferred): go to the [Security tab](https://github.com/aallan/vera/security/advisories/new) and choose "Report a vulnerability". The report stays within GitHub and allows coordinated disclosure.

2. **Email**: send details to **alasdair@babilim.co.uk** if you prefer.

In either case, include:

- A description of the vulnerability
- Steps to reproduce
- Any relevant Vera code or compiler output

You should receive a response within 72 hours. We will work with you to understand the issue and coordinate a fix before any public disclosure.

## Scope

Security issues in the following areas are in scope:

- The reference compiler (arbitrary code execution, path traversal, etc.)
- The WASM runtime sandbox (escape, capability leaks)
- The verification system (unsound verification, false proofs)

Issues in the language specification that affect soundness of the type system or contract system are also relevant and can be reported via the same channel.

## CI Security Practices

Automated security scanning runs on every push to `main` and every pull request. A pull request that changes only the VS Code extension's own files skips the dependency audit and the SBOM.

- **`ruff check --select S vera/`** (lint job): Bandit-equivalent security rules over the compiler source, for patterns such as unsafe `subprocess` use, hard-coded secrets and insecure HTTP calls. Each finding is fixed or suppressed with a `# noqa: SXXX` annotation that gives the reason.
- **`pip-audit --skip-editable`** (dependency-audit job): checks every installed package for known CVEs against PyPI's vulnerability data, pip-audit's default service. The local editable `vera` install is skipped; every third-party dependency is audited. A known unfixed CVE in a transitive dependency is suppressed with `--ignore-vuln` and a comment to revisit it when a fix ships.
- **CycloneDX SBOM** (sbom job): generates a [CycloneDX](https://cyclonedx.org) JSON Software Bill of Materials with `cyclonedx-py environment`, recording the full transitive dependency tree for each CI run. The SBOM is uploaded as a CI artifact kept for 90 days, for supply-chain auditing.
- **Gitleaks** (security job): full-history secret scanning.

### Workflow hardening

Every CI job declares least-privilege permissions, `contents: read` unless it needs more: the security job also takes `security-events: write` for GitHub advisory integration, matrix-gate `actions: read`, and matrix-issue `issues: write` to file a failed nightly cell. `matrix-rerun.yml`, which re-runs a run on `main` that lost only cells GitHub dropped unrun, holds `actions: write` to re-run its jobs and `checks: read` to read their annotations; it reads the run's job names and annotations as data, compared and never put into a command. Every `actions/checkout` step in `ci.yml` and `release.yml` sets `persist-credentials: false`, so the `GITHUB_TOKEN` is not stored in `.git/config` for the lifetime of the runner.

Third-party GitHub Actions are pinned to major-version tags and kept current by Dependabot (`github-actions` ecosystem, `.github/dependabot.yml`). `codecov/codecov-action` is also pinned to a commit SHA, because Codecov's acquisition by Harness raises the risk that its floating tag is repointed; see [#712](https://github.com/aallan/vera/issues/712) and the CI-workarounds table in [`KNOWN_ISSUES.md`](KNOWN_ISSUES.md) for the revisit trigger.

One `zizmor` finding is acknowledged and left open: `secrets-outside-env`, for the two coverage uploads in `ci.yml`. They read the repository secret `CODECOV_TOKEN` in jobs that have no deployment environment, and zizmor's remedy is to hold the secret in a GitHub environment and attach those jobs to it. The token is a Codecov upload token: a leaked one lets its holder upload false coverage reports for this repository, and gives no access to GitHub. `fail_ci_if_error: false` does not limit that; it means a missing or invalid token does not block CI.

The jobs that run the test suite install the development tools from `uv.lock` and resolve the runtime dependencies (`z3-solver`, `wasmtime`, `lark`) afresh, so the suite runs on what `pip install veralang` gives a user. Four of them hold a credential while they do: the two coverage uploads above, and `nightly-stress.yml` and `nightly-generator.yml`, which hold `issues: write` to file a failed run. This is accepted and left as it is. A compromised release of one of those three packages reaches every install of Vera before it reaches these jobs; `issues: write` opens, edits and closes issues in this repository, and cannot push code, change a release or publish one. In `release.yml` the job that builds and installs the wheel holds `contents: read` alone, and the jobs that publish and create the release receive its artifact and install nothing.
